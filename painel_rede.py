"""
Sentinela - monitor, segurança e otimização da rede de casa (Windows). Só biblioteca padrão do Python.
Mede ping/latência, lista os aparelhos do Wi-Fi, registra quedas e velocidade e mostra tudo
numa janela própria. O servidor só aceita conexões deste computador (127.0.0.1), exige uma
chave de abertura + cookie de sessão e só varre redes privadas. Use só na sua própria rede.
"""
import base64, csv, ctypes, hashlib, hmac, struct, shutil, stat, ipaddress, json, math, os, re, secrets, socket, subprocess, sys, threading, time, urllib.request, webbrowser, zlib
from urllib.parse import parse_qs, urlsplit
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    import winsound
except ImportError:
    winsound = None

VERSAO = "9.20"
NOME = "Sentinela"
INTERVALO_PING = 3      # segundos entre medições
INTERVALO_SCAN = 60     # segundos entre varreduras de aparelhos
HISTORICO = 600         # pontos mantidos na tela (~30 min)
BASE = (os.path.join(os.environ.get("APPDATA", os.path.expanduser("~")), "PainelDeRede")
        if os.name == "nt" else os.path.dirname(os.path.abspath(__file__)))
os.makedirs(BASE, exist_ok=True)  # nomes dos aparelhos e histórico ficam aqui
ARQ_PING = os.path.join(BASE, "ping_log.csv")
ARQ_DISP = os.path.join(BASE, "dispositivos.json")
ARQ_CFG = os.path.join(BASE, "config.json")
ARQ_Q = os.path.join(BASE, "quedas.json")
ARQ_LENT = os.path.join(BASE, "lentidoes.json")
ARQ_V = os.path.join(BASE, "velocidade.json")
VEL_MINUTOS = 60        # teste de velocidade automático a cada hora
UA = {"User-Agent": "Mozilla/5.0 PainelDaRede"}
SEM_JANELA = getattr(subprocess, "CREATE_NO_WINDOW", 0)
WIN = os.name == "nt"

lock = threading.Lock()
ultimo = [time.time(), False]  # último acesso da janela do painel; houve janela?
OCULTO = "--oculto" in sys.argv
TOKEN = secrets.token_urlsafe(16)  # senha de sessão: sem ela nenhuma alteração é aceita
PORTA = [0]
cfg, quedas, pendentes = {}, [], []
lentidoes = []
vel = deque(maxlen=600)
vel_estado = {"rodando": False, "erro": ""}
vel_evt = threading.Event()
dren_lock = threading.Lock()
q_est = {"falhas": 0}
MAC = re.compile(r"^([0-9a-f]{2}(-[0-9a-f]{2}){5}|este-pc)\Z")
HOST = re.compile(r"^[A-Za-z0-9][A-Za-z0-9.-]{0,59}\Z")
ARQ_E = os.path.join(BASE, "eventos.json")
ARQ_S = os.path.join(BASE, "sessao.json")
ARQ_REDES = os.path.join(BASE, "redes.json")
KEY = secrets.token_urlsafe(24)   # chave de abertura: sem ela a página não é entregue
SID = secrets.token_urlsafe(24)   # cookie de sessão (HttpOnly, SameSite=Strict)
BASE_ALVOS = ["Roteador", "Google DNS (8.8.8.8)", "Cloudflare (1.1.1.1)", "Site (google.com)"]
PADRAO = {"int_ping": 3, "int_scan": 60, "lat_alta": 150, "vel_on": True, "vel_min": 180,
          "alerta_novo": True, "alerta_queda": True, "bipe": True, "inicio_win": False, "extras": [], "tema": "escuro",
          "notif_win": True, "segundo_plano": False, "plano": 0, "url_versao": "", "atualizar_auto": True, "dns_auto": False, "operadora": "", "servicos": [], "aprendido": [], "aviso_login": True, "resumo_on": True, "resumo_hora": 20, "resumo_ultimo": "", "lento_on": True, "lento_pct": 70, "lento_n": 3, "lento_avisado": False, "isca_on": False, "isca_ignorar": [], "bloqueados": [], "correcoes_feitas": []}
eventos, ev_lock = [], threading.Lock()
hist, alvos, disp = {}, {}, {}
info = {"pc": {}, "gateway": None, "ip": None, "rede": None, "scan": None, "escaneando": False}


def agora():
    return datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def _codepage():
    """Os comandos do Windows (netsh, ping, arp...) respondem na página de código do console, não em UTF-8."""
    if WIN:
        try:
            import ctypes
            return "cp%d" % ctypes.windll.kernel32.GetOEMCP()
        except Exception:
            return "cp850"
    return "utf-8"


CP = _codepage()


def decodificar(b):
    """Alguns Windows respondem em UTF-8 e outros na página de código do console: tenta UTF-8 certinho e, se não der, usa a página do console."""
    try:
        return b.decode("utf-8")
    except UnicodeDecodeError:
        try:
            return b.decode(CP, "ignore")
        except LookupError:
            return b.decode("utf-8", "ignore")


def rodar(cmd, t=10):
    try:
        b = subprocess.run(cmd, capture_output=True, timeout=t, creationflags=SEM_JANELA).stdout
    except (subprocess.TimeoutExpired, OSError):
        return ""
    return decodificar(b)


def ping(host, ms=1000):
    cmd = ["ping", "-n", "1", "-w", str(ms), host] if WIN else ["ping", "-c", "1", "-W", "1", host]
    return ler_ping(rodar(cmd, 5))


def tcp(host, porta=443):
    t = time.time()
    try:
        socket.create_connection((host, porta), timeout=2).close()
        return max(1, round((time.time() - t) * 1000))
    except OSError:
        return None


IP_RE = re.compile(r"^\d{1,3}(\.\d{1,3}){3}\Z")


def resiliente(f):
    """Se a tarefa falhar por um erro inesperado, registra e tenta de novo (nunca para em silêncio)."""
    def corpo(*a):
        while True:
            try:
                return f(*a)
            except Exception as e:
                log("sistema", f"Erro interno em {f.__name__}: {str(e)[:80]}. Tentando de novo.")
                if f.__name__ == "loop_scan":
                    info["escaneando"] = False
                time.sleep(10)
    corpo.__name__ = f.__name__
    return corpo


def ler_ping(texto):
    """Latência em ms a partir da saída do ping (português ou inglês); None se não respondeu."""
    m = re.search(r"(?:tempo|time)\s*[=<]\s*([\d.,]+)\s*ms", texto, re.I)
    if not m:
        return None
    try:
        return max(1, round(float(m.group(1).replace(",", "."))))
    except ValueError:
        return None


def ler_rotas(texto):
    """(gateway, ip deste PC, rede) a partir de 'route print -4'. Com várias rotas padrão, vale a de menor métrica."""
    linhas = [ln.split() for ln in texto.splitlines()]
    padrao = [(int(t[4]), t[2], t[3]) for t in linhas
              if len(t) >= 5 and t[0] == "0.0.0.0" and t[1] == "0.0.0.0"
              and IP_RE.match(t[2]) and IP_RE.match(t[3]) and t[4].isdigit()]
    if not padrao:
        return None, None, None
    _, gw, ip = min(padrao)
    rede = None
    for t in linhas:
        if (len(t) >= 4 and IP_RE.match(t[0]) and IP_RE.match(t[1]) and ip in t[2:]
                and t[0] != "0.0.0.0" and t[1] != "255.255.255.255"):
            try:
                r = ipaddress.ip_network(f"{t[0]}/{t[1]}", strict=False)
                if ipaddress.ip_address(ip) in r and r.num_addresses > 2:
                    rede = r
                    break
            except ValueError:
                continue
    return gw, ip, rede


def rede_segura(ip, rede):
    """Só varre redes privadas de tamanho razoável; fora disso não varre nada."""
    try:
        a = ipaddress.ip_address(ip)
    except ValueError:
        return None
    if a.version != 4 or not a.is_private or a.is_loopback or a.is_link_local:
        return None
    if rede is None or rede.prefixlen < 22:
        rede = ipaddress.ip_network(f"{ip}/24", strict=False)
    return rede


def descobrir_rede():
    ip = None
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))  # não envia nada: só descobre qual placa de rede seria usada
        ip = s.getsockname()[0]
        s.close()
    except OSError:
        pass
    gw, rede = None, None
    if WIN:
        gw, ip2, rede = ler_rotas(rodar(["route", "print", "-4"]))
        ip = ip2 or ip
    else:
        m = re.search(r"default via (\d+\.\d+\.\d+\.\d+)", rodar(["ip", "route", "show", "default"]))
        gw = m.group(1) if m else None
    return gw, ip, (rede_segura(ip, rede) if ip else None)


def ler_arp(texto, rede):
    """{mac: ip} dos aparelhos da rede, a partir de 'arp -a'."""
    achados = {}
    for ip, mac in re.findall(r"(\d+\.\d+\.\d+\.\d+)\s+([0-9a-f]{2}(?:[-:][0-9a-f]{2}){5})", texto, re.I):
        mac = mac.lower().replace(":", "-")
        if mac in ("ff-ff-ff-ff-ff-ff", "00-00-00-00-00-00") or mac.startswith("01-00-5e"):
            continue
        try:
            a = ipaddress.ip_address(ip)
        except ValueError:
            continue
        if a in rede and a not in (rede.broadcast_address, rede.network_address):
            achados[mac] = ip
    return achados


def ler_wifi(texto):
    """(nome da rede Wi-Fi, sinal em %) a partir de 'netsh wlan show interfaces'."""
    m = re.search(r"^\s*SSID\s*:\s*(.+?)\s*$", texto, re.M)
    n = re.search(r"^\s*(?:Sinal|Signal)\s*:\s*(\d+)\s*%", texto, re.M | re.I)
    return (m.group(1)[:40] if m else ""), (int(n.group(1)) if n else None)


def ler_chave_wifi(texto):
    """Senha em 'netsh wlan show profile ... key=clear' (inglês ou português)."""
    m = re.search(r"^\s*(?:Key Content|Conte.{1,4}do d[ae] chave)\s*:\s*(.+?)\s*$", texto, re.M | re.I)
    return m.group(1) if m else ""


def senha_wifi_atual():
    """(ssid, senha) da rede Wi-Fi conectada, lida do Windows. Nunca é salva nem registrada."""
    if not WIN:
        return "", ""
    ssid = ler_wifi(rodar(["netsh", "wlan", "show", "interfaces"], 5))[0]
    if not ssid:
        return "", ""
    return ssid, ler_chave_wifi(rodar(["netsh", "wlan", "show", "profile", "name=" + ssid, "key=clear"], 8))


arp_pares = []


def salvar_disp():
    salvar_json(arq_disp(), disp)


CICLOS_CHEIA = 5  # varredura completa a cada N buscas; nas outras, só os aparelhos já conhecidos
_varr = {"rede": None, "n": 0}


def cutucar(ips):
    """Manda um pacote UDP vazio a cada endereço: o Windows pergunta quem é o dono (ARP) sem abrir nenhum programa. Falhas são ignoradas."""
    try:
        so = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    except OSError:
        return
    try:
        so.setblocking(False)
        for ip in ips:
            try:
                so.sendto(b"", (ip, 9))
            except OSError:
                pass
    finally:
        so.close()


def alvos_varredura(rede, completa):
    """Quais endereços receberão ping nesta busca. Função pura (sem rede)."""
    todos = [str(i) for i in rede.hosts()]
    if completa:
        return todos
    with lock:
        conh = {d.get("ip") for m, d in disp.items() if m != "este-pc"}
    return [i for i in todos if i in conh]


_lat = {}


def varrer(rede):
    chave = str(rede)
    if _varr["rede"] != chave:
        _varr.update(rede=chave, n=0)
    completa = _varr["n"] % CICLOS_CHEIA == 0
    _varr["n"] += 1
    todos = [str(i) for i in rede.hosts()]
    if not completa:
        cutucar(todos)
    ips = alvos_varredura(rede, completa)
    _lat.clear()
    if ips:
        with ThreadPoolExecutor(max_workers=64) as ex:
            for i, ms in zip(ips, ex.map(lambda i: ping(i, 300), ips)):
                if ms is not None:
                    _lat[i] = ms
    texto = rodar(["arp", "-a"])
    arp_pares[:] = ler_arp_pares(texto, rede)
    return ler_arp(texto, rede)


def ler_json(arq, padrao):
    try:
        with open(arq, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, type(padrao)) else padrao
    except (OSError, ValueError):
        return padrao


_ult_grav = {}


def salvar_json(arq, dados, forte=False):
    """Grava em arquivo temporário e troca de uma vez, para um corte de energia não corromper nada."""
    try:
        txt = json.dumps(dados, indent=2, ensure_ascii=False)
        if _ult_grav.get(arq) == txt and os.path.exists(arq):
            return  # nada mudou desde a última gravação: poupa o disco
        tmp = arq + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(txt)
        os.replace(tmp, arq)
        _ult_grav[arq] = txt
    except OSError:
        if forte:
            raise


def _blob():
    import ctypes
    from ctypes import wintypes

    class BLOB(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("pb", ctypes.POINTER(ctypes.c_char))]
    return ctypes, BLOB


def _dpapi(dados, funcao):
    ctypes, BLOB = _blob()
    buf = ctypes.create_string_buffer(dados, len(dados))
    ent, sai = BLOB(len(dados), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char))), BLOB()
    if not getattr(ctypes.windll.crypt32, funcao)(ctypes.byref(ent), None, None, None, None, 0, ctypes.byref(sai)):
        raise OSError(funcao)
    r = ctypes.string_at(sai.pb, sai.cb)
    ctypes.windll.kernel32.LocalFree(sai.pb)
    return r


def proteger(txt):
    """Criptografa o token com a conta do Windows (DPAPI); se falhar, guarda sem criptografia."""
    if WIN:
        try:
            return "w:" + base64.b64encode(_dpapi(txt.encode(), "CryptProtectData")).decode()
        except Exception:
            log("seguranca", "Não consegui cifrar um segredo com a conta do Windows; ele ficou guardado sem cifra na pasta protegida.")
    return "p:" + txt


def revelar(v):
    try:
        if v.startswith("w:"):
            return _dpapi(base64.b64decode(v[2:]), "CryptUnprotectData").decode()
        return v[2:] if v.startswith("p:") else None
    except Exception:
        return None


def telegram(texto):
    tok = revelar(cfg.get("tg_token", ""))
    chat = cfg.get("tg_chat")
    if not tok or not chat:
        return False
    try:
        req = urllib.request.Request(
            f"https://api.telegram.org/bot{tok}/sendMessage",
            data=json.dumps({"chat_id": chat, "text": texto}).encode(),
            headers={"Content-Type": "application/json", **UA})
        urllib.request.urlopen(req, timeout=10).read()
        return True
    except Exception:
        return False


def avisar(texto, cat=None):
    """Põe o aviso na fila; é enviado quando houver internet."""
    if cat in ("novo", "queda", "seguranca", "vigia"):
        notificar(NOME, texto)
    if (cat == "novo" and not conf("alerta_novo")) or (cat == "queda" and not conf("alerta_queda")):
        return
    if cfg.get("tg_token") and cfg.get("tg_chat"):
        pendentes.append(texto)
        del pendentes[:-20]


def _min_queda(q, agora_dt):
    try:
        ini = datetime.strptime(q["inicio"], "%Y-%m-%d %H:%M:%S")
        fim = datetime.strptime(q["fim"], "%Y-%m-%d %H:%M:%S") if q.get("fim") else agora_dt
        return max(0, int((fim - ini).total_seconds() // 60))
    except (KeyError, TypeError, ValueError):
        return 0


def linhas_seguranca(itens, mudancas, toques, isca_on, suspeitas, hoje):
    """Linhas de segurança do resumo diário. Função pura: lê só o que recebe e ignora dados quebrados."""
    itens, mudancas, toques, suspeitas = [x if isinstance(x, list) else [] for x in (itens, mudancas, toques, suspeitas)]
    l = []
    ruins = [i for i in (itens or []) if isinstance(i, dict) and i.get("nivel") in ("ruim", "aviso")]
    if itens:
        l.append(f"Segurança do Windows: {len(ruins)} ponto(s) para corrigir ({', '.join(str(i.get('titulo', ''))[:40] for i in ruins[:3])})." if ruins else "Segurança do Windows: tudo certo.")
    mh = [m for m in (mudancas or []) if isinstance(m, dict) and str(m.get("quando", "")).startswith(hoje)]
    if mh:
        l.append(f"Mudanças no Windows hoje: {len(mh)} (veja na aba Segurança).")
    if isca_on:
        th = [e for e in (toques or []) if isinstance(e, dict) and str(e.get("quando", "")).startswith(hoje)]
        l.append(f"Isca na rede: {len(th)} toque(s) hoje." if th else "Isca na rede: ninguém bateu hoje.")
    sp = [x for x in (suspeitas or []) if isinstance(x, dict)]
    if sp:
        l.append(f"Conexões suspeitas no momento: {len(sp)}.")
    return l


def montar_resumo(dispositivos, lista_quedas, lista_acessos, agora_dt, pc, seg=()):
    """Texto do resumo do dia (puro: só lê os dados que recebe)."""
    hoje = agora_dt.strftime("%Y-%m-%d")
    ap = [(m, v) for m, v in dispositivos.items() if m != "este-pc" and not v.get("meu")]
    on = sum(1 for m, v in ap if v.get("online"))
    falta = sum(1 for m, v in ap if not v.get("conf"))
    novos = sum(1 for m, v in ap if str(v.get("primeira", "")).startswith(hoje))
    qs = [q for q in lista_quedas if str(q.get("inicio", "")).startswith(hoje)]
    mins = sum(_min_queda(q, agora_dt) for q in qs)
    ac = [a for a in lista_acessos if str(a.get("quando", "")).startswith(hoje)]
    ent, err = sum(1 for a in ac if a.get("tipo") == "entrou"), sum(1 for a in ac if a.get("tipo") in ("falhou", "bloqueado"))
    l = [f"Resumo do dia {agora_dt.strftime('%d/%m')} (computador {pc})",
         f"Aparelhos: {on} online agora de {len(ap)} conhecidos" + (f"; {falta} ainda sem conferir." if falta else "; todos conferidos."),
         f"Aparelhos novos hoje: {novos}." if novos else "Nenhum aparelho novo hoje.",
         (f"Quedas hoje: {len(qs)} (cerca de {mins} min no total)." if qs else "Nenhuma queda hoje."),
         f"Painel: {ent} entrada(s)" + (f" e {err} senha(s) errada(s)." if err else ", nenhuma senha errada.")]
    return "\n".join(l + [str(x) for x in (seg or ())])


def resumo_devido(c, agora_dt):
    """True quando já passou da hora escolhida e o resumo de hoje ainda não foi enviado."""
    if not c.get("resumo_on", True):
        return False
    try:
        hora = int(c.get("resumo_hora", 20))
    except (TypeError, ValueError):
        hora = 20
    return agora_dt.hour >= max(0, min(23, hora)) and c.get("resumo_ultimo", "") != agora_dt.strftime("%Y-%m-%d")


def enviar_resumo():
    with lock:
        d = {m: dict(v) for m, v in disp.items()}
    with ac_lock:
        a = list(acessos)
    agora_dt = datetime.now()
    try:
        seg = linhas_seguranca(audit.get("itens"), persist.get("mudancas"), isca["eventos"], conf("isca_on"), conx.get("suspeitas"), agora_dt.strftime("%Y-%m-%d"))
    except Exception:
        seg = []
    txt = montar_resumo(d, list(quedas), a, agora_dt, socket.gethostname()[:40], seg)
    avisar(txt)
    return txt


@resiliente
def loop_resumo():
    time.sleep(90)
    while True:
        if resumo_devido(cfg, datetime.now()) and cfg.get("tg_token") and cfg.get("tg_chat"):
            enviar_resumo()
            cfg["resumo_ultimo"] = datetime.now().strftime("%Y-%m-%d")
            salvar_json(ARQ_CFG, cfg)
            log("alerta", "Resumo do dia enviado.")
        time.sleep(60)


def drenar():
    if not dren_lock.acquire(False):
        return
    try:
        while pendentes:
            if telegram(pendentes[0]):
                log("alerta", "Aviso enviado ao Telegram.")
                pendentes.pop(0)
            else:
                break
    finally:
        dren_lock.release()


def acompanhar(res):
    """Registra quedas: 2 rodadas seguidas sem resposta abrem uma queda; a volta fecha."""
    rot_ok = res.get("Roteador", 0) is not None
    ext_ok = any(v is not None for k, v in res.items() if k != "Roteador")
    msg = None
    with lock:
        aberta = bool(quedas) and quedas[-1].get("fim") is None
        if rot_ok and ext_ok:
            q_est["falhas"] = 0
            if aberta:
                q = quedas[-1]
                q["fim"] = agora()
                salvar_json(ARQ_Q, quedas)
                onde = "do Wi-Fi/roteador" if q["tipo"] == "roteador" else "da internet"
                msg = f"A conexão voltou. Queda {onde} das {q['inicio'][11:]} às {q['fim'][11:]}."
        else:
            q_est["falhas"] += 1
            if q_est["falhas"] == 2 and not aberta:
                pc_ = info.get("pc") or {}
                quedas.append({"inicio": agora(), "fim": None, "tipo": "roteador" if not rot_ok else "internet",
                               "falhou": [n for n, v in res.items() if v is None], "ok": [n for n, v in res.items() if v is not None],
                               "antes": contexto_antes(), "conexao": pc_.get("tipo"), "sinal": pc_.get("sinal")})
                del quedas[:-200]
                salvar_json(ARQ_Q, quedas)
                onde = "do Wi-Fi/roteador" if quedas[-1]["tipo"] == "roteador" else "da internet"
                log("queda", f"Queda {onde} começou.")
                notificar(NOME, f"A conexão caiu (queda {onde}).")
    if msg:
        log("queda", msg)
        avisar(msg, "queda")
    vigiar_lentidao(res)
    if ext_ok and pendentes:
        threading.Thread(target=drenar, daemon=True).start()


FONTES_DOWN = ["https://speed.cloudflare.com/__down?bytes=10000000",
               "https://proof.ovh.net/files/10Mb.dat",
               "http://speedtest.tele2.net/10MB.zip"]
UP_URL = "https://speed.cloudflare.com/__up"
LIMITE_DOWN = 150_000_000  # teto de dados baixados por teste (bytes)
JANELA_DOWN = 10           # segundos de download
JANELA_UP = 8              # segundos de upload
LIMITE_UP = 60_000_000      # teto de dados enviados por teste (bytes)
CONEXOES = 6               # conexões em paralelo
_BLOCO = os.urandom(65536)


def _baixar(url, fim, cont, cl):
    try:
        while time.time() < fim and cont[0] < LIMITE_DOWN:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=10) as f:
                while time.time() < fim and cont[0] < LIMITE_DOWN:
                    b = f.read(65536)
                    if not b:
                        break
                    with cl:
                        cont[0] += len(b)
    except Exception as e:
        cont[1] = str(e)[:80]


def calcular_vazao(pontos, aquec=2.0):
    """Mbps sustentados a partir de [(segundos, bytes acumulados)]: descarta o início (partida lenta do TCP) e as quedas passageiras. Função pura."""
    if len(pontos) < 2:
        return None
    util = [p for p in pontos if p[0] >= aquec]
    if len(util) < 3:
        util = pontos  # teste curto (conexão muito rápida): usa tudo
    taxas = [(b1 - b0) * 8 / (t1 - t0) / 1e6 for (t0, b0), (t1, b1) in zip(util, util[1:]) if t1 > t0 and b1 >= b0]
    if not taxas:
        return None
    taxas.sort(reverse=True)
    top = taxas[:max(1, round(len(taxas) * 0.8))]
    return round(sum(top) / len(top), 1)


class _Corpo:
    """Corpo de upload que conta os bytes à medida que o Windows os envia."""
    def __init__(self, n, cont, cl):
        self.n, self.cont, self.cl, self.pos = n, cont, cl, 0

    def read(self, k=-1):
        if self.pos >= self.n:
            return b""
        k = 16384 if k is None or k < 0 else min(k, 65536)
        k = min(k, self.n - self.pos)
        self.pos += k
        with self.cl:
            self.cont[0] += k
        return _BLOCO[:k]


def _subir(url, fim, cont, cl):
    try:
        while time.time() < fim and cont[0] < LIMITE_UP:
            req = urllib.request.Request(url, data=_Corpo(2_000_000, cont, cl), method="POST",
                                         headers={"Content-Type": "application/octet-stream", "Content-Length": "2000000", **UA})
            urllib.request.urlopen(req, timeout=30).read()
    except Exception as e:
        cont[1] = str(e)[:80]


def _medir(alvo, args, janela):
    """Roda CONEXOES threads em paralelo e amostra o contador a cada 0,5 s. Devolve (Mbps, bytes, erro)."""
    cont, cl = [0, ""], threading.Lock()
    t0 = time.time()
    ths = [threading.Thread(target=alvo, args=args + (t0 + janela, cont, cl), daemon=True) for _ in range(CONEXOES)]
    for th in ths:
        th.start()
    pontos = []
    while time.time() < t0 + janela + 0.3 and any(th.is_alive() for th in ths):
        with cl:
            pontos.append((time.time() - t0, cont[0]))
        time.sleep(0.5)
    for th in ths:
        th.join(timeout=15)
    with cl:
        pontos.append((time.time() - t0, cont[0]))
    return calcular_vazao(pontos), cont[0], cont[1]


def medir_latencia(host, n=6):
    v = [ping(host, 1000) for _ in range(n)]
    ok_ = [x for x in v if x is not None]
    return (mediana(ok_) if ok_ else None), jitter(v)


_link = {"t": 0, "v": {}}


def link_pc():
    """Velocidade que a placa de rede (cabo) ou o Wi-Fi deste PC negociou com o roteador, em Mbps."""
    if time.time() - _link["t"] < 20 and _link["v"]:
        return _link["v"]
    v = {}
    out = ps("try{$i=[int](Get-NetRoute -DestinationPrefix '0.0.0.0/0'|sort RouteMetric|select -First 1).InterfaceIndex;$a=Get-NetAdapter -InterfaceIndex $i;"
             "@{nome=$a.Name;desc=$a.InterfaceDescription;rx=[int64]$a.ReceiveLinkSpeed;tx=[int64]$a.TransmitLinkSpeed;tipo=[string]$a.PhysicalMediaType}|ConvertTo-Json -Compress}catch{}", 15)
    try:
        j = json.loads(out[out.index("{"):out.rindex("}") + 1])
        v = {"nome": re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", str(j.get("desc") or j.get("nome") or ""))[:60], "rx": round((j.get("rx") or 0) / 1e6) or None,
             "tx": round((j.get("tx") or 0) / 1e6) or None, "tipo": str(j.get("tipo") or "")[:30]}
    except ValueError:
        v = {}
    _link.update(t=time.time(), v=v)
    return v


def teste_velocidade():
    """Ping e oscilação, download e upload com várias conexões em paralelo, medidos neste computador até servidores na internet."""
    r = {"data": agora(), "operadora": conf("operadora"), "down": None, "up": None, "erro": "", "ping": None, "jitter": None, "ping_rot": None, "servidor": "",
         "link_rx": None, "link_tx": None, "link_tipo": "", "link_nome": "", "conexoes": CONEXOES}
    r["ping"], r["jitter"] = medir_latencia("1.1.1.1")
    if info.get("gateway"):
        r["ping_rot"] = medir_latencia(info["gateway"], 5)[0]
    lk = link_pc()
    r.update(link_rx=lk.get("rx"), link_tx=lk.get("tx"), link_tipo=lk.get("tipo", ""), link_nome=lk.get("nome", ""))
    erros = []
    for url in FONTES_DOWN:
        mbps, total, erro = _medir(_baixar_s, (url,), JANELA_DOWN)
        if mbps is not None and total > 500_000:
            r["down"], r["servidor"] = mbps, url.split("/")[2]
            break
        erros.append(f"{url.split('/')[2]}: {erro or 'sem dados'}")
    if r["down"] is None:
        r["erro"] = "Download falhou (" + "; ".join(erros) + ")."
    mbps, total, erro = _medir(_subir, (UP_URL,), JANELA_UP)
    if mbps is not None and total > 200_000:
        r["up"] = mbps
    else:
        r["erro"] = (r["erro"] + " Upload falhou: " + (erro or "sem dados")).strip()
    return r


def _baixar_s(url, fim, cont, cl):
    _baixar(url, fim, cont, cl)


def gargalo(r, plano=0):
    """Explica onde está o limite da velocidade medida: PC/Wi-Fi, roteador ou operadora. Função pura."""
    if not r or r.get("down") is None:
        return None
    d, link, tipo = r["down"], r.get("link_rx"), r.get("link_tipo") or ""
    wifi = "802.11" in tipo
    linhas = [f"Medido neste computador, do PC até um servidor na internet ({r.get('servidor') or 'servidor de teste'}). O caminho passa pela placa de rede, pelo roteador e pela operadora: é a velocidade que você realmente recebe."]
    nivel = "ok"
    if link:
        linhas.append(f"Placa de rede deste PC: {link} Mbps negociados com o roteador ({'Wi-Fi' if wifi else 'cabo'}). Esse é o teto do trecho PC até roteador.")
    if r.get("ping_rot") is not None:
        linhas.append(f"Ping até o roteador: {r['ping_rot']} ms" + (f". Até a internet: {r['ping']} ms." if r.get("ping") is not None else "."))
    if link and plano and link < plano * 0.95:
        nivel = "aviso"
        linhas.append(f"Limite no PC: a placa negocia só {link} Mbps, abaixo do plano de {plano} Mbps. Neste computador a velocidade contratada nunca será atingida. " + ("Chegue mais perto do roteador, use a faixa de 5 GHz ou um cabo." if wifi else "Troque o cabo (use Cat5e ou Cat6) ou a porta do roteador."))
    elif link and d >= link * (0.55 if wifi else 0.85):
        nivel = "aviso"
        linhas.append(f"Limite no PC: o teste chegou perto do máximo da ligação com o roteador ({d} de {link} Mbps). O gargalo é o Wi-Fi ou a placa, não a operadora.")
    elif plano and d < plano * 0.7:
        nivel = "aviso"
        linhas.append(f"O PC aguentaria mais, mas o teste deu {d} Mbps ({round(100 * d / plano)}% do plano de {plano}). O limite está no roteador ou na operadora. Teste com o cabo direto no roteador para confirmar.")
    else:
        linhas.append("Nenhum gargalo aparente entre o PC e a internet.")
    return {"nivel": nivel, "linhas": linhas}


def velocidade_abaixo(testes, plano, pct, n):
    """True se os últimos n testes com resultado ficaram TODOS abaixo de pct% do plano contratado."""
    try:
        plano, pct, n = float(plano), float(pct), max(1, int(n))
    except (TypeError, ValueError):
        return False
    if plano <= 0:
        return False
    ult = [t.get("down") for t in testes if isinstance(t, dict) and isinstance(t.get("down"), (int, float))][-n:]
    return len(ult) >= n and all(d < plano * pct / 100 for d in ult)


def checar_lento():
    """Avisa uma vez quando a internet fica abaixo do plano por vários testes seguidos, e outra quando volta ao normal."""
    if not conf("lento_on"):
        return
    n, pct, plano = conf("lento_n"), conf("lento_pct"), conf("plano")
    with lock:
        t = list(vel)
    if velocidade_abaixo(t, plano, pct, n):
        if not cfg.get("lento_avisado"):
            ult = [x["down"] for x in t if isinstance(x.get("down"), (int, float))][-max(1, int(n)):]
            cfg["lento_avisado"] = True
            salvar_json(ARQ_CFG, cfg)
            avisar(f"Internet lenta: os últimos {len(ult)} testes deram em média {sum(ult) / len(ult):.0f} Mbps, abaixo de {pct}% do seu plano de {plano} Mbps.", "vigia")
    elif cfg.get("lento_avisado") and t and isinstance(t[-1].get("down"), (int, float)) and t[-1]["down"] >= float(plano) * float(pct) / 100:
        cfg["lento_avisado"] = False
        salvar_json(ARQ_CFG, cfg)
        avisar(f"A velocidade da internet voltou ao normal ({t[-1]['down']:.0f} Mbps no último teste).", "vigia")


@resiliente
def loop_vel():
    vel_evt.wait(45)  # dá tempo de a janela abrir
    while True:
        manual = vel_evt.is_set()
        fora = bool(quedas) and quedas[-1].get("fim") is None
        if manual and fora:
            vel_estado["erro"] = "A conexão está fora do ar agora, então o teste foi adiado. Tente de novo quando ela voltar."
            log("velocidade", "Teste de velocidade adiado: a conexão está fora do ar agora.")
        if (conf("vel_on") or manual) and not fora:
            vel_estado["rodando"] = True
            try:
                r = teste_velocidade()
            except Exception as e:  # nunca deixa a tela presa em "Testando…"
                log("sistema", f"Erro no teste de velocidade: {str(e)[:80]}")
                r = {"down": None, "up": None, "erro": "O teste falhou por um erro inesperado. Tente de novo."}
            vel_estado["rodando"], vel_estado["erro"] = False, r["erro"]
            if r["down"] is not None or r["up"] is not None:
                with lock:
                    vel.append(r)
                    salvar_json(ARQ_V, list(vel))
                checar_lento()
                log("velocidade", f"Velocidade: {r['down']} Mbps de download e {r['up']} Mbps de upload. {r['erro']}".strip())
            else:
                log("velocidade", "O teste de velocidade falhou. " + r["erro"])
        vel_evt.clear()
        vel_evt.wait(conf("vel_min") * 60)


def acao(caminho, d, eu=None):
    if caminho == "/api/nome":
        mac = str(d["mac"])
        if not MAC.match(mac):
            return {"erro": "mac inválido"}
        with lock:
            if mac in disp:
                novo_nome = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", str(d.get("nome", "")))[:40]
                if novo_nome and novo_nome != disp[mac].get("nome", ""):
                    linha_aparelho(disp[mac], "Renomeado para " + novo_nome)
                disp[mac]["nome"] = novo_nome
                disp[mac]["novo"] = False
                salvar_disp()
        return {}
    if caminho in ("/api/conf", "/api/grupo", "/api/vigiar"):
        mac = str(d.get("mac", ""))
        if not MAC.match(mac):
            return {"erro": "mac inválido"}
        with lock:
            x = disp.get(mac)
            if not x or x.get("meu"):
                return {"erro": "Aparelho não encontrado."}
            nome = x.get("nome") or x.get("host") or x.get("ip")
            if caminho == "/api/conf":
                on = bool(d.get("conf"))
                x["conf"] = on
                if on:
                    x["novo"] = False
                    x.pop("desc_av", None)
                linha_aparelho(x, "Marcado como confiável" if on else "Deixou de ser confiável")
                log("aparelho", f"{nome}: " + ("marcado como confiável." if on else "deixou de ser confiável."))
            elif caminho == "/api/grupo":
                g = limpar_grupo(d.get("grupo", ""))
                if g:
                    x["grupo"] = g
                else:
                    x.pop("grupo", None)
                linha_aparelho(x, f"Grupo: {g}" if g else "Saiu do grupo")
            else:
                try:
                    mn = int(d.get("min", 10))
                except (TypeError, ValueError, OverflowError):
                    return {"erro": "Tempo inválido."}
                if not 1 <= mn <= 1440:
                    return {"erro": "Use de 1 a 1440 minutos."}
                on = bool(d.get("vigiar"))
                x["vigiar"], x["vigia_min"] = on, mn
                x.pop("vigia_av", None)
                linha_aparelho(x, f"Passou a ser vigiado (aviso se sumir por {mn} min)" if on else "Deixou de ser vigiado")
            salvar_disp()
        return {"ok": True}
    if caminho == "/api/inv-modo":
        cfg["inv_modo"] = bool(d.get("on"))
        salvar_json(ARQ_CFG, cfg, True)
        log("seguranca", "Modo inventário " + ("ligado: aparelhos que não são confiáveis geram aviso ao entrar." if cfg["inv_modo"] else "desligado."))
        return {"ok": True}
    if caminho == "/api/resumo-agora":
        if not (cfg.get("tg_token") and cfg.get("tg_chat")):
            return {"erro": "O Telegram ainda não está configurado."}
        return {"ok": True, "texto": enviar_resumo()}
    if caminho == "/api/conf-todos":
        with lock:
            n = 0
            for m, x in disp.items():
                if m == "este-pc" or x.get("meu") or x.get("intruso") or x.get("conf"):
                    continue
                x["conf"], x["novo"] = True, False
                linha_aparelho(x, "Marcado como confiável (todos de uma vez)")
                n += 1
            salvar_disp()
        log("aparelho", f"{n} aparelho(s) marcados como confiáveis de uma vez.")
        return {"ok": True, "n": n}
    if caminho == "/api/velocidade":
        vel_evt.set()
        return {}
    if caminho == "/api/ajustes":
        def lim(k, a, b):
            return min(b, max(a, int(d[k])))
        novo = {"int_ping": lim("int_ping", 2, 30), "int_scan": lim("int_scan", 30, 600),
                "vel_min": lim("vel_min", 15, 1440), "lat_alta": lim("lat_alta", 50, 1000)}
        for k in ("vel_on", "alerta_novo", "alerta_queda", "bipe", "inicio_win", "notif_win", "segundo_plano", "atualizar_auto", "resumo_on", "lento_on"):
            novo[k] = bool(d.get(k, conf(k)))
        try:
            novo["resumo_hora"] = min(23, max(0, int(d.get("resumo_hora", conf("resumo_hora")))))
        except (TypeError, ValueError, OverflowError):
            novo["resumo_hora"] = conf("resumo_hora")
        novo["lento_pct"] = lim("lento_pct", 30, 100) if "lento_pct" in d else conf("lento_pct")
        novo["lento_n"] = lim("lento_n", 2, 10) if "lento_n" in d else conf("lento_n")
        novo["lento_avisado"] = conf("lento_avisado")
        novo["plano"] = lim("plano", 0, 10000) if "plano" in d else conf("plano")
        novo["operadora"] = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>&\"']", "", str(d.get("operadora", conf("operadora")))).strip()[:40]
        url = str(d.get("url_versao", conf("url_versao"))).strip()
        novo["url_versao"] = url if re.match(r"^https://[\w.-]+(:\d+)?/[\w./%~+-]{0,200}\Z", url) else ""
        ex, usados = [], set(BASE_ALVOS)
        for e in list(d.get("extras", []))[:5]:
            nome = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", str(e["nome"])).strip().lstrip("=+-@")[:30]
            host = str(e["host"]).strip()
            if nome and nome not in usados and HOST.match(host):
                ex.append({"nome": nome, "host": host})
                usados.add(nome)
        novo["extras"] = ex
        cfg.update(novo)
        salvar_json(ARQ_CFG, cfg, True)
        montar_alvos()
        aplicar_inicio(novo["inicio_win"])
        log("sistema", "Configurações alteradas.")
        return {"ok": True}
    if caminho == "/api/config":
        tok, chat = str(d["token"]).strip(), str(d["chat"]).strip()
        if not (re.match(r"^\d{5,}:[A-Za-z0-9_-]{30,}\Z", tok) and re.match(r"^-?\d{3,}\Z", chat)):
            return {"erro": "Token ou chat id com formato inválido. Confira se copiou inteiro."}
        cfg["tg_token"], cfg["tg_chat"] = proteger(tok), chat
        salvar_json(ARQ_CFG, cfg, True)
        log("alerta", "Alertas do Telegram ligados.")
        return {"ok": True}
    if caminho == "/api/telegram-teste":
        ok = telegram("Teste da Sentinela: os alertas estão funcionando.")
        log("alerta", "Teste de aviso no Telegram: " + ("enviado." if ok else "falhou."))
        return {"ok": ok}
    if caminho == "/api/telegram-remover":
        cfg.pop("tg_token", None)
        cfg.pop("tg_chat", None)
        salvar_json(ARQ_CFG, cfg, True)
        log("alerta", "Alertas do Telegram desligados.")
        return {}
    if caminho == "/api/tema":
        t = str(d.get("tema", ""))
        if t not in ("auto", "claro", "escuro"):
            return {"erro": "tema inválido"}
        cfg["tema"] = t
        salvar_json(ARQ_CFG, cfg, True)
        return {"ok": True}
    if caminho == "/api/limpar":
        with lock:
            quedas.clear()
            lentidoes.clear()
            vel.clear()
            q_est["falhas"] = 0
            for arq in (ARQ_Q, ARQ_LENT, ARQ_V, ARQ_PING, ARQ_PING + ".antigo", ARQ_SERV):
                try:
                    os.remove(arq)
                except OSError:
                    pass
        with ev_lock:
            eventos.clear()
            try:
                os.remove(ARQ_E)
            except OSError:
                pass
        log("sistema", "Histórico e registro apagados.")
        return {"ok": True}
    if caminho == "/api/tipo":
        mac, t = str(d["mac"]), str(d.get("tipo", ""))
        if not MAC.match(mac) or (t and t not in TIPOS_PT):
            return {"erro": "dados inválidos"}
        with lock:
            mudou = 0
            if mac in disp:
                linha_aparelho(disp[mac], ("Tipo definido por você: " + TIPOS_PT.get(t, t)) if t else "Tipo voltou ao automático")
                if t:
                    disp[mac]["tipo_manual"] = t
                else:
                    disp[mac].pop("tipo_manual", None)
                if aprender_tipo(disp[mac], t):
                    salvar_json(ARQ_CFG, cfg, True)
                antes = {m: x.get("tipo") for m, x in disp.items()}
                for m, x in disp.items():
                    x["tipo"], x["tipo_motivo"] = classificar(x, x.get("ip") == info["gateway"])
                mudou = sum(1 for m, x in disp.items() if m != mac and antes.get(m) != x["tipo"])
                salvar_disp()
        return {"ok": True, "mudou": mudou}
    if caminho == "/api/reidentificar":
        with lock:
            for dd in disp.values():
                dd["ident_t"] = 0
        return {"ok": True}
    if caminho == "/api/seguranca":
        return {"ok": em_fundo("seguranca", coletar_seguranca)}
    if caminho == "/api/canais":
        return {"ok": em_fundo("canais", escanear_canais)}
    if caminho == "/api/dns-teste":
        return {"ok": em_fundo("dns", testar_dns)}
    if caminho == "/api/ping":
        host = str(d.get("host", "")).strip().lower()
        if host != "roteador" and not (HOST.match(host) and (re.search(r"[a-z]", host) or IP_RE.match(host))):
            return {"erro": "endereço inválido"}
        return {"ok": em_fundo("ping", fazer_ping, host, min(50, max(5, int(d.get("n", 20)))))}
    if caminho == "/api/autoteste":
        return {"ok": em_fundo("autoteste", autoteste)}
    if caminho == "/api/lixo-analisar":
        return {"ok": em_fundo("lixo", analisar_lixo)}
    if caminho == "/api/lixo-limpar":
        validos = {c[0] for c in categorias_lixo()} | ({"lixeira"} if WIN else set())
        ids = [i for i in d.get("ids", []) if isinstance(i, str) and i in validos][:10]
        if not ids:
            return {"erro": "nada selecionado"}
        return {"ok": em_fundo("lixo", limpar_lixo, ids)}
    if caminho in ROTAS_FERR:
        if not eu or papel_de(eu) != "admin":
            return {"erro": "Só administradores usam as ferramentas de rede."}
        if caminho == "/api/ferr-trace":
            d_ = destino_valido(d.get("destino"))
            if not d_:
                return {"erro": "Destino inválido. Use um nome (exemplo.com) ou um IP."}
            log("seguranca", f"{eu} traçou a rota até {d_}.")
            return {"ok": em_fundo("trace", rodar_trace, d_)}
        if caminho == "/api/ferr-conex":
            log("seguranca", f"{eu} consultou as conexões ativas do computador.")
            return {"ok": em_fundo("conex", coletar_conexoes)}
        if caminho == "/api/ferr-rede":
            return {"ok": em_fundo("cfgrede", coletar_cfg_rede)}
        if caminho == "/api/ferr-wifi":
            log("seguranca", f"{eu} procurou redes Wi-Fi por perto.")
            return {"ok": em_fundo("canais", escanear_canais)}
        if caminho == "/api/ferr-dns":
            tp_, srv_ = str(d.get("tipo", "A")), str(d.get("servidor", ""))
            if tp_ not in TIPOS_DNS or not IP_RE.match(srv_):
                return {"erro": "Escolha um tipo de registro e um servidor DNS válido (IPv4)."}
            nm_ = str(d.get("nome", "")).strip()
            if not nm_ or len(nm_) > 253:
                return {"erro": "Digite um nome (exemplo.com.br)."}
            return {"ok": em_fundo("dnsq", consultar_dns, nm_, tp_, srv_)}
        if caminho == "/api/ferr-mtu":
            return {"ok": em_fundo("mtu", testar_mtu)}
        if caminho == "/api/ferr-nat":
            return {"ok": em_fundo("nat", rodar_nat)}
        if caminho == "/api/ferr-porta":
            if not destino_valido(d.get("host")) or not str(d.get("porta", "")).strip().isdigit() or not 1 <= int(str(d.get("porta")).strip()) <= 65535:
                return {"erro": "Informe um endereço válido e uma porta de 1 a 65535."}
            return {"ok": em_fundo("porta", testar_porta, d.get("host"), d.get("porta"))}
        if caminho == "/api/ferr-cert":
            if not destino_valido(d.get("host")):
                return {"erro": "Endereço inválido. Use um nome como exemplo.com."}
            return {"ok": em_fundo("cert", verificar_cert, d.get("host"))}
        if caminho == "/api/ferr-wol":
            m_ = d.get("mac")
            if not (isinstance(m_, str) and m_ in disp):
                return {"erro": "Aparelho desconhecido."}
            return {"ok": em_fundo("wol", acordar, m_)}
        return {"ok": em_fundo("ippub", atualizar_ippub)}
    if caminho == "/api/bloquear":
        ip_, erro_ = validar_ip_bloqueio(d.get("ip"))
        if erro_:
            return {"erro": erro_}
        return {"ok": em_fundo("bloqueio", bloquear_ip, ip_, bool(d.get("bloquear", True)))}
    if caminho == "/api/saude-agora":
        return {"ok": True, "novos": [p_["texto"] for p_ in verificar_saude()], "problemas": list(saude["problemas"])}
    if caminho == "/api/defender-agora":
        return {"ok": em_fundo("defender", verificar_defender)}
    if caminho == "/api/auditoria-agora":
        return {"ok": em_fundo("auditoria", verificar_auditoria)}
    if caminho == "/api/corrigir":
        k_ = d.get("chave")
        c_ = CORRECOES.get(k_) if isinstance(k_, str) else None
        if not c_ or not (c_["undo"] if d.get("desfazer") else c_["fix"]):
            return {"erro": "Essa correção não existe."}
        return {"ok": em_fundo("correcao", corrigir_seg, k_, bool(d.get("desfazer")))}
    if caminho == "/api/conexoes-agora":
        return {"ok": em_fundo("conexoes", verificar_conexoes)}
    if caminho == "/api/logons-agora":
        return {"ok": em_fundo("logons", ler_logons)}
    if caminho == "/api/isca-config":
        cfg["isca_on"] = bool(d.get("ligada"))
        salvar_json(ARQ_CFG, cfg, True)
        return {"ok": True}
    if caminho == "/api/isca-ignorar":
        ip_ = d.get("ip")
        try:
            ip_ = str(ipaddress.ip_address(ip_)) if isinstance(ip_, str) else None
        except ValueError:
            ip_ = None
        if not ip_:
            return {"erro": "Endereço inválido."}
        lista = [x for x in (cfg.get("isca_ignorar") or []) if isinstance(x, str)]
        if ip_ not in lista:
            lista.append(ip_)
        cfg["isca_ignorar"] = lista[-50:]
        salvar_json(ARQ_CFG, cfg, True)
        with isca_lock:
            isca["eventos"] = [e for e in isca["eventos"] if e["ip"] != ip_]
            salvar_json(ARQ_ISCA, {"eventos": isca["eventos"], "total": isca["total"]})
        return {"ok": True}
    if caminho == "/api/persist-agora":
        return {"ok": em_fundo("persist", verificar_persistencia)}
    if caminho == "/api/eventos-win":
        return {"ok": em_fundo("eventos", ler_eventos_win)}
    if caminho == "/api/pc-saude":
        return {"ok": em_fundo("pcsaude", ler_saude_pc)}
    if caminho == "/api/inicio-listar":
        return {"ok": em_fundo("inicio", listar_inicio)}
    if caminho == "/api/inicio-alternar":
        nome = str(d.get("nome", ""))[:80]
        return {"ok": em_fundo("inicio", alternar_inicio, nome, bool(d.get("ativar")))}
    if caminho == "/api/diag-rodar":
        diag["res"] = diagnosticar(contexto_diag()[0])
        log("otimizacao", "Diagnóstico: " + diag["res"]["causa"])
        return {"ok": True}
    if caminho == "/api/horas":
        return {"ok": em_fundo("horas", calc_horarios)}
    if caminho == "/api/apps":
        return {"ok": em_fundo("apps", apps_internet)}
    if caminho == "/api/rota":
        host = str(d.get("host", "")).strip().lower()
        if not HOST.match(host) or not re.search(r"[a-z]", host) and not IP_RE.match(host):
            return {"erro": "endereço inválido"}
        return {"ok": em_fundo("rota", fazer_rota, host)}
    if caminho == "/api/dns-aplicar":
        par = DNS_PARES.get(str(d.get("servidor", "")))
        if not par:
            return {"erro": "servidor não permitido"}
        return {"ok": em_fundo("dnsmudar", trocar_dns, par)}
    if caminho == "/api/dns-voltar":
        return {"ok": em_fundo("dnsmudar", voltar_dns)}
    if caminho == "/api/dns-auto":
        cfg["dns_auto"] = bool(d.get("ligado"))
        salvar_json(ARQ_CFG, cfg, True)
        log("sistema", "Troca automática de DNS " + ("ligada." if cfg["dns_auto"] else "desligada."))
        return {"ok": True}
    if caminho == "/api/carga-teste":
        fora = bool(quedas) and quedas[-1].get("fim") is None
        if fora:
            return {"erro": "A conexão está fora do ar agora."}
        return {"ok": em_fundo("carga", testar_carga)}
    if caminho == "/api/rot-carga-teste":
        fora = bool(quedas) and quedas[-1].get("fim") is None
        if fora:
            return {"erro": "A conexão está fora do ar agora."}
        return {"ok": em_fundo("rotcarga", testar_roteador_carga)}
    if caminho == "/api/atualizacao":
        if not em_fundo("atualizacao", checar_atualizacao, True):  # clique explícito = instala se houver versão nova
            return {"ok": False}
        for _ in range(70):  # espera o resultado para responder na hora, em vez de deixar a pessoa sem saber
            if "atualizacao" not in otim["rodando"]:
                break
            time.sleep(0.5)
        return {"ok": True, "resultado": texto_atualizacao(atualiz, VERSAO)}
    if caminho == "/api/atualizar-agora":
        if not man_pend:
            return {"erro": "Nenhuma atualização pendente."}
        return {"ok": em_fundo("atualizar", instalar_atualizacao)}
    if caminho == "/api/abrir-roteador":
        gw = info["gateway"]
        if gw and IP_RE.match(gw) and ipaddress.ip_address(gw).is_private:
            webbrowser.open(f"http://{gw}/")
            return {"ok": True}
        return {"erro": "Roteador não identificado."}
    if caminho == "/api/relatorio":
        try:
            with open(ARQ_REL, "w", encoding="utf-8") as f:
                f.write(gerar_relatorio(estado()))
            if WIN:
                os.startfile(ARQ_REL)
        except OSError:
            return {"erro": "Não consegui criar o relatório."}
        log("sistema", "Relatório da rede criado.")
        return {"ok": True}
    if caminho == "/api/diagnostico-arquivo":
        try:
            with open(ARQ_DIAG, "w", encoding="utf-8") as f:
                f.write(gerar_diagnostico(estado()))
            if WIN:
                os.startfile(ARQ_DIAG)
        except OSError:
            return {"erro": "Não consegui criar o arquivo."}
        log("sistema", "Diagnóstico da Sentinela gerado.")
        return {"ok": True}
    if caminho == "/api/relatorio-operadora":
        dias = 30 if int(d.get("dias", 30)) >= 30 else 7
        with lock:
            testes_, quedas__ = [dict(v) for v in vel], [dict(q) for q in quedas]
        try:
            with open(ARQ_REL_OP, "w", encoding="utf-8") as f:
                f.write(gerar_relatorio_operadora(dias, testes_, conf("plano"), conf("operadora"), quedas__, dict(info["pc"])))
            if WIN:
                os.startfile(ARQ_REL_OP)
        except OSError:
            return {"erro": "Não consegui criar o relatório."}
        log("sistema", f"Relatório para a operadora criado ({dias} dias).")
        return {"ok": True}
    if caminho == "/api/encerrar":
        log("sistema", "Sentinela encerrada pelo usuário.")
        threading.Timer(0.5, lambda: os._exit(0)).start()
        return {"ok": True}
    if caminho == "/api/rede-nome":
        i = str(d["id"])
        if i not in redes_conh:
            return {"erro": "rede desconhecida"}
        nome = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>]", "", str(d.get("nome", ""))).strip()[:40]
        if not nome:
            return {"erro": "dê um nome"}
        redes_conh[i]["nome"] = nome
        salvar_json(ARQ_REDES, redes_conh, True)
        return {"ok": True}
    if caminho == "/api/rede-varrer":
        i = str(d["id"])
        if i not in redes_conh:
            return {"erro": "rede desconhecida"}
        redes_conh[i]["varrer"] = bool(d["varrer"])
        salvar_json(ARQ_REDES, redes_conh, True)
        log("sistema", f"Busca de aparelhos {'autorizada' if d['varrer'] else 'desligada'} na rede {redes_conh[i]['nome']}.")
        return {"ok": True}
    if caminho == "/api/rede-esquecer":
        i = str(d["id"])
        if i not in redes_conh or i == perfil["id"]:
            return {"erro": "não dá para esquecer a rede atual"}
        nome = redes_conh.pop(i)["nome"]
        salvar_json(ARQ_REDES, redes_conh, True)
        try:
            os.remove(os.path.join(BASE, f"dispositivos_{i}.json"))
        except OSError:
            pass
        log("sistema", f"Rede {nome} esquecida.")
        return {"ok": True}
    if caminho == "/api/servicos-salvar":
        itens = limpar_servicos(d.get("itens", []))
        with lock:
            cfg["servicos"] = itens
            salvar_json(ARQ_CFG, cfg, True)
        serv_evt.set()
        log("sistema", f"Lista de serviços da empresa salva ({len(itens)}).")
        return {"ok": True, "n": len(itens)}
    if caminho == "/api/reiniciar-rede":
        return {"ok": em_fundo("reparo", reiniciar_conexao)}
    if caminho == "/api/reparo":
        return {"ok": em_fundo("reparo", reparar_conexao, bool(d.get("completo")))}
    if caminho == "/api/rot-verificar":
        return {"ok": em_fundo("rotvig", verificar_roteador)}
    if caminho == "/api/rot-aceitar":
        f_ = foto_roteador()
        with lock:
            r_ = redes_conh.get(perfil["id"])
            if not f_ or r_ is None:
                return {"erro": "Roteador não identificado."}
            r_["rot_base"] = f_
            salvar_json(ARQ_REDES, redes_conh)
            rot_vig.update(alt=[], assin="", quando=agora(), rede=perfil["id"])
        log("seguranca", "Estado atual do roteador aceito como normal.")
        return {"ok": True}
    if caminho == "/api/intruso":
        mac = str(d["mac"])
        if not MAC.match(mac) or mac == "este-pc":
            return {"erro": "mac inválido"}
        with lock:
            if mac not in disp or disp[mac].get("meu"):
                return {"erro": "aparelho não encontrado"}
            disp[mac]["intruso"] = bool(d.get("marcado"))
            disp[mac]["novo"] = False
            nome_ = disp[mac].get("nome") or disp[mac].get("ip")
            salvar_disp()
        log("seguranca", f"{nome_} ({mac}) " + ("marcado como intruso: bloqueie no roteador. Aviso se voltar à rede." if d.get("marcado") else "não é mais vigiado como intruso."))
        return {"ok": True}
    if caminho == "/api/wifi-senha":
        ok_, espera_, _ = conferir_usuario(eu or "", str(d.get("senha", "")))
        if not ok_:
            return {"erro": "Senha errada." if not espera_ else "Muitas tentativas seguidas: aguarde.", "espera": espera_}
        ssid, senha = senha_wifi_atual()
        return {"ssid": ssid, "senha": senha}
    if caminho == "/api/senha-gerar":
        senha, bits = gerar_senha(int(d.get("tamanho", 16)), "facil" if d.get("tipo") != "max" else "max")
        return {"senha": senha, "bits": bits, "forca": forca_senha(bits)}
    if caminho == "/api/rot-check":
        item_, marcado = str(d["item"]), bool(d["marcado"])
        r = redes_conh.get(perfil["id"])
        if item_ not in ROT_ITENS or r is None:
            return {"erro": "item inválido"}
        lista = set(r.get("lista", []))
        (lista.add if marcado else lista.discard)(item_)
        r["lista"] = sorted(lista)
        salvar_json(ARQ_REDES, redes_conh, True)
        return {"ok": True}
    if caminho == "/api/senha-trocada":
        r = redes_conh.get(perfil["id"])
        if r is None:
            return {"erro": "rede desconhecida"}
        r["senha_trocada"] = datetime.now().strftime("%Y-%m-%d")
        salvar_json(ARQ_REDES, redes_conh, True)
        log("seguranca", "Troca da senha do roteador registrada.")
        return {"ok": True}
    if caminho == "/api/limpeza":
        ac = str(d.get("acao", ""))
        if ac not in LIMPEZAS and ac != "tudo":
            return {"erro": "ação inválida"}
        return {"ok": em_fundo("limpeza", limpar, ac, bool(d.get("admin")))}
    if caminho == "/api/abrir-pasta":
        if WIN:
            try:
                os.startfile(BASE)
            except OSError:
                return {"erro": "Não consegui abrir a pasta."}
        return {"ok": True}
    return {"erro": "desconhecido"}


def conf(k):
    return cfg.get(k, PADRAO[k])


def sanear_cfg(c):
    """Um config.json com valor de tipo errado (editado à mão ou corrompido) volta ao padrão em vez de travar telas."""
    n = 0
    for k, pad in PADRAO.items():
        if k not in c:
            continue
        v = c[k]
        ok = (isinstance(v, list) if isinstance(pad, list) else isinstance(v, bool) if isinstance(pad, bool)
              else isinstance(v, (int, float)) and not isinstance(v, bool) if isinstance(pad, (int, float)) else isinstance(v, str))
        if not ok:
            c[k] = list(pad) if isinstance(pad, list) else pad
            n += 1
    return n


def log(tipo, texto):
    with ev_lock:
        eventos.append({"quando": agora(), "tipo": tipo, "texto": texto})
        del eventos[:-500]
        try:
            salvar_json(ARQ_E, eventos)
        except OSError:
            pass


def q(t):
    return t.replace("'", "''")


def aplicar_inicio(ligar):
    """Liga/desliga a abertura junto com o Windows (atalho na pasta Inicializar)."""
    if not WIN:
        return
    try:
        pasta = os.path.join(os.environ["APPDATA"], "Microsoft", "Windows", "Start Menu", "Programs", "Startup")
        antigo = os.path.join(pasta, "Painel da rede.lnk")
        if os.path.exists(antigo):
            os.remove(antigo)
        lnk = os.path.join(pasta, "Sentinela.lnk")
        if not ligar:
            if os.path.exists(lnk):
                os.remove(lnk)
            return
        import sys
        exe = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
        script = os.path.abspath(__file__)
        ps = ("$l=(New-Object -ComObject WScript.Shell).CreateShortcut('%s');$l.TargetPath='%s';"
              "$l.Arguments='-I \"%s\"%s';$l.WorkingDirectory='%s';$l.IconLocation='%s';$l.Save()"
              % (q(lnk), q(exe), q(script), " --oculto" if conf("segundo_plano") else "", q(os.path.dirname(script)), q(os.path.join(os.path.dirname(script), "icone.ico"))))
        subprocess.run(["powershell", "-NoProfile", "-Command", ps], creationflags=SEM_JANELA, timeout=20, check=True)
    except Exception:
        log("sistema", "Não consegui alterar a abertura junto com o Windows.")


def montar_alvos():
    gw = info["gateway"]
    novos = {}
    if gw:
        novos["Roteador"] = lambda: ping(gw)
    novos["Google DNS (8.8.8.8)"] = lambda: ping("8.8.8.8")
    novos["Cloudflare (1.1.1.1)"] = lambda: ping("1.1.1.1")
    novos["Site (google.com)"] = lambda: tcp("google.com")
    for e in conf("extras"):
        novos[e["nome"]] = (lambda h: (lambda: ping(h)))(e["host"])
    with lock:
        alvos.clear()
        alvos.update(novos)
        for n in novos:
            hist.setdefault(n, deque(maxlen=HISTORICO))
        for n in [n for n in hist if n not in novos]:
            del hist[n]


_nome_con = {"t": 0, "v": ""}


def dados_pc():
    """Nome do computador, IP e (se for Wi-Fi) nome da rede e força do sinal."""
    pc = {"nome": socket.gethostname()[:40], "ip": info["ip"], "wifi": "", "sinal": None, "conexao": "", "tipo": "", "gateway": info.get("gateway") or ""}
    if WIN:
        pc["wifi"], pc["sinal"] = ler_wifi(rodar(["netsh", "wlan", "show", "interfaces"], 5))
        if time.time() - _nome_con["t"] > 60:
            out = ps("try{$i=[int](Get-NetRoute -DestinationPrefix '0.0.0.0/0'|sort RouteMetric|select -First 1).InterfaceIndex;"
                     "(Get-NetConnectionProfile -InterfaceIndex $i).Name}catch{}", 12).strip().splitlines()
            _nome_con.update(t=time.time(), v=re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", out[0])[:60] if out else "")
        pc["conexao"] = _nome_con["v"]
    pc["tipo"] = "Wi-Fi" if pc["wifi"] else "Cabo"
    return pc


@resiliente
def loop_pc():
    while True:
        try:
            info["pc"] = dados_pc()
        except Exception:
            pass
        time.sleep(15)


def nome_host(ip):
    try:
        return re.sub(r"[^\w-]", "", socket.gethostbyaddr(ip)[0].split(".")[0])[:40]
    except Exception:
        return ""


# ---- várias redes: cada rede tem a sua lista de aparelhos ------------------------------
redes_conh = {}          # id -> dados da rede
perfil = {"id": None}


def achar_mac(texto, ip):
    """Endereço físico de um IP, a partir de 'arp -a'."""
    m = re.search(r"(?<![\d.])%s\s+([0-9a-f]{2}(?:[-:][0-9a-f]{2}){5})" % re.escape(ip or "x"), texto, re.I)
    return m.group(1).lower().replace(":", "-") if m else None


def id_rede(gw_mac, ssid, gw):
    """Identifica a rede pelo endereço físico do roteador (ou, sem ele, pelo nome do Wi-Fi e IP do roteador)."""
    return hashlib.sha1((gw_mac or f"{ssid}|{gw}").encode()).hexdigest()[:10]


def descobrir_perfil():
    gw, ip, rede = descobrir_rede()
    mac, ssid = None, ""
    if gw:
        for _ in range(2):
            ping(gw, 300)
            mac = achar_mac(rodar(["arp", "-a"]), gw)
            if mac:
                break
    if WIN:
        ssid = ler_wifi(rodar(["netsh", "wlan", "show", "interfaces"], 5))[0]
    return {"gw": gw, "ip": ip, "rede": rede, "gw_mac": mac, "ssid": ssid}


def arq_disp():
    return os.path.join(BASE, f"dispositivos_{perfil['id']}.json") if perfil["id"] else ARQ_DISP


def mesma_rede(d):
    r = redes_conh.get(perfil["id"]) if perfil["id"] else None
    return bool(r and d["gw"] == r.get("gw") and (not d["gw_mac"] or not r.get("gw_mac") or d["gw_mac"] == r.get("gw_mac")))


def varrer_liberado():
    r = redes_conh.get(perfil["id"])
    return bool(r and r.get("varrer"))


def trocar_rede(d):
    """Passa a acompanhar a rede d. Redes novas começam só com a medição de conexão: procurar aparelhos exige autorização."""
    pid = id_rede(d["gw_mac"], d["ssid"], d["gw"]) if d["gw"] else None
    aviso_gemea = None
    with lock:
        if perfil["id"] and perfil["id"] in redes_conh:
            salvar_json(arq_disp(), disp)
        primeira_vez = not redes_conh
        migrar = primeira_vez and os.path.exists(ARQ_DISP)
        novo = bool(pid) and pid not in redes_conh
        if novo:
            nome = d["ssid"] or ("Rede " + (d["gw"] or ""))
            igual = [r for r in redes_conh.values() if d["ssid"] and r.get("ssid") == d["ssid"] and r.get("gw") == d["gw"]]
            if igual:
                aviso_gemea = f"Você está numa rede chamada {d['ssid']}, igual à sua rede salva, mas com outro roteador."
            redes_conh[pid] = {"nome": nome[:40], "ssid": d["ssid"], "gw": d["gw"], "gw_mac": d["gw_mac"], "primeira": agora(),
                               "varrer": primeira_vez}  # a primeira rede (a de quem instalou) já vale como autorizada
        if pid:
            r = redes_conh[pid]
            r.update(gw=d["gw"], ssid=d["ssid"] or r.get("ssid", ""), ultima=agora())
            if d["gw_mac"]:
                r["gw_mac"] = d["gw_mac"]
            salvar_json(ARQ_REDES, redes_conh)
        perfil["id"] = pid
        info.update(gateway=d["gw"], ip=d["ip"], rede=str(d["rede"]) if d["rede"] else None, perfil=pid, arp_alerta="")
        if migrar and pid:
            salvar_json(arq_disp(), limpar_disp(ler_json(ARQ_DISP, {})))
        disp.clear()
        disp.update(limpar_disp(ler_json(arq_disp(), {})))  # sem rede identificada, usa a lista antiga (compatibilidade)
        for x in disp.values():
            x["online"] = False
        seg.update(itens=[], nota=None, quando=None)
        otim.update(canais=None, dns=None, carga=None, gemea=None)
        ssdp_cache.update(t=0, dados={})
    montar_alvos()
    nome = redes_conh[pid]["nome"] if pid else "sem rede"
    log("sistema", f"Rede atual: {nome}." + (" Rede nova: só estou medindo a conexão; procurar aparelhos precisa da sua autorização." if novo and not redes_conh[pid]["varrer"] else ""))
    if aviso_gemea:
        log("seguranca", "ATENÇÃO: " + aviso_gemea)
        avisar("Atenção: " + aviso_gemea + " Se você não trocou o roteador, não confie nesta rede.", "seguranca")


@resiliente
def loop_rede():
    """Percebe quando o computador muda de rede (outro Wi-Fi, cabo, VPN) e troca a lista de aparelhos."""
    while True:
        time.sleep(20)
        d = descobrir_perfil()
        atual = redes_conh.get(perfil["id"]) if perfil["id"] else None
        if atual and mac_roteador_mudou(atual, d):
            par = (atual["gw_mac"], d["gw_mac"])
            if par not in _mac_avisado:
                _mac_avisado.add(par)
                log("seguranca", f"O endereço físico do roteador mudou de {par[0]} para {par[1]}.")
                avisar(f"Atenção: o endereço físico (MAC) do roteador {d['gw']} mudou de {par[0]} para {par[1]} na rede {d['ssid'] or 'atual'}. "
                       "Se você não trocou o roteador, pode ser um ataque de falsificação de endereço (ARP spoofing). Se você acabou de mudar de rede, ignore.", "seguranca")
        if d["gw"] and not mesma_rede(d):
            trocar_rede(d)
            info["pc"] = dados_pc()
        elif d["gw"]:  # mesma rede: o IP do computador pode ter mudado
            info["ip"], info["rede"] = d["ip"], (str(d["rede"]) if d["rede"] else None)


@resiliente
def loop_scan():
    ciclo1, tentou, visto = True, set(), None
    while True:
        if not info["rede"] or not varrer_liberado():
            info["escaneando"] = False
            time.sleep(5)
            continue
        if visto != perfil["id"]:
            visto, ciclo1, tentou = perfil["id"], True, set()
        rede = ipaddress.ip_network(info["rede"])
        pid_ciclo = perfil["id"]
        with lock:
            primeira = not any(m != "este-pc" for m in disp)
            info["escaneando"] = True
        achados = varrer(rede)
        if pid_ciclo != perfil["id"]:  # mudou de rede no meio da varredura: descarta
            continue
        mac_gw, susp, motivo = suspeita_arp(list(arp_pares), info["gateway"], None)
        if motivo != info.get("arp_alerta", ""):
            info["arp_alerta"] = motivo
            if susp:
                log("seguranca", "ATENÇÃO: " + motivo)
                avisar("Atenção: possível ataque na sua rede. " + motivo, "seguranca")
        irmaos = {}
        with lock:
            cand_priv = {m: dict(d) for m, d in disp.items() if privado(m) and m != "este-pc" and m not in achados}
            novos_priv = [(m, ip) for m, ip in achados.items() if m not in disp and privado(m) and ip != info["gateway"]][:6]
        if cand_priv and novos_priv:
            try:  # um celular com endereço privado pode ter trocado de endereço: confere o nome de rede antes de chamar de "novo"
                with ThreadPoolExecutor(max_workers=4) as ex:
                    nomes_n = list(ex.map(lambda x: [nome_host(x[1]), sonda_mdns(x[1]), sonda_nbstat(x[1])], novos_priv))
                usados = set()
                for (m, _), nm in zip(novos_priv, nomes_n):
                    o = casar_privado(nm, {k: v for k, v in cand_priv.items() if k not in usados})
                    if o:
                        irmaos[m] = o
                        usados.add(o)
            except Exception:
                irmaos = {}
        with lock:
            for mac, ip in achados.items():
                rot = ip == info["gateway"]
                if mac not in disp and irmaos.get(mac) in disp:
                    r_ = fundir_privado(disp, mac, ip, irmaos[mac], agora())
                    log("aparelho", f"{r_.get('nome') or ip} voltou com outro endereço Wi-Fi privado. Não é um aparelho novo.")
                elif mac not in disp:
                    disp[mac] = {"ip": ip, "nome": "Roteador" if rot else "", "primeira": agora(),
                                 "novo": not primeira and not rot}
                    if not primeira and not rot:
                        log("aparelho", f"Aparelho novo na rede: {ip} ({mac}).")
                        avisar(f"Aparelho novo na rede {redes_conh.get(perfil['id'], {}).get('nome', '')}: {ip} ({mac}).", "novo")
                        if winsound and conf("bipe"):
                            winsound.Beep(1000, 400)
                elif not ciclo1 and not disp[mac].get("online"):
                    log("aparelho", f"{disp[mac].get('nome') or ip} entrou na rede.")
                    if not rot and deve_alertar_desconhecido(disp[mac], time.time(), cfg.get("inv_modo")):
                        log("seguranca", f"Aparelho desconhecido entrou na rede: {disp[mac].get('nome') or ip} ({mac}).")
                        avisar(f"Aparelho desconhecido entrou na rede (modo inventário): {disp[mac].get('nome') or ip} ({mac}).", "novo")
                if disp[mac].get("intruso") and (ciclo1 or not disp[mac].get("online")):
                    aviso_i = f"O aparelho que você marcou como intruso ({ip}, {mac}) está conectado à rede. Bloqueie no roteador e troque a senha do Wi-Fi."
                    log("seguranca", "ATENÇÃO: " + aviso_i)
                    avisar("Atenção: " + aviso_i, "seguranca")
                if disp[mac].get("ip") and disp[mac]["ip"] != ip and not rot:
                    linha_aparelho(disp[mac], f"Endereço mudou de {disp[mac]['ip']} para {ip}")
                disp[mac]["ip"], disp[mac]["ultima"] = ip, agora()
                ms_ = _lat.get(ip)
                lh_ = disp[mac].setdefault("lat_hist", [])
                lh_.append(ms_)
                del lh_[:-20]
                disp[mac]["lat"] = ms_
            for mac, d in disp.items():
                if mac == "este-pc":
                    continue
                if not ciclo1 and d.get("online") and mac not in achados:
                    log("aparelho", f"{d.get('nome') or d['ip']} saiu da rede.")
                d["online"] = mac in achados
                registrar_presenca(d, d["online"], time.time())
                ev_ = checar_vigia(d, time.time())
                if ev_ == "sumiu":
                    msg_ = f"O aparelho vigiado {d.get('nome') or d.get('host') or d['ip']} ({d['ip']}) está fora da rede há mais de {d.get('vigia_min', 10)} min."
                    log("aparelho", msg_)
                    avisar(msg_, "vigia")
                elif ev_ == "voltou":
                    msg_ = f"O aparelho vigiado {d.get('nome') or d.get('host') or d['ip']} ({d['ip']}) voltou para a rede."
                    log("aparelho", msg_)
                    avisar(msg_, "vigia")
            if info["ip"]:
                d = disp.setdefault("este-pc", {"ip": info["ip"], "nome": socket.gethostname()[:40],
                                                "primeira": agora(), "novo": False})
                d.update(ip=info["ip"], online=True, ultima=agora(), meu=True)
            salvar_disp()
            pend = [(m, d["ip"]) for m, d in disp.items()
                    if m != "este-pc" and d.get("online") and not d.get("nome") and not d.get("host") and m not in tentou]
        if pend:  # tenta descobrir o nome que o aparelho usa na rede
            tentou.update(m for m, _ in pend)
            with ThreadPoolExecutor(max_workers=8) as ex:
                nomes = list(ex.map(lambda x: nome_host(x[1]), pend))
            with lock:
                for (m, _), n in zip(pend, nomes):
                    if n and m in disp:
                        disp[m]["host"] = n
                salvar_disp()
        with lock:
            info["scan"], info["escaneando"] = agora(), False
        ciclo1 = False
        time.sleep(conf("int_scan"))



@resiliente
def loop_ping():
    ciclos = 0
    with ThreadPoolExecutor(max_workers=8) as ex:
        while True:
            t0 = time.time()
            if ult_ciclo[0] and t0 - ult_ciclo[0] > max(90, conf("int_ping") * 10):
                tratar_pausa(ult_ciclo[0], t0)
            with lock:
                snap = dict(alvos)
            nomes = list(snap)
            res = list(ex.map(lambda n: snap[n](), nomes))
            quando = agora()
            with lock:
                for n, ms in zip(nomes, res):
                    hist.setdefault(n, deque(maxlen=HISTORICO)).append(ms)
            ciclos += 1
            try:  # se o arquivo estiver aberto no Excel, só pula esta gravação
                if ciclos % 200 == 1 and os.path.exists(ARQ_PING) and os.path.getsize(ARQ_PING) > 10_000_000:
                    os.replace(ARQ_PING, ARQ_PING + ".antigo")
                novo = not os.path.exists(ARQ_PING)
                with open(ARQ_PING, "a", newline="", encoding="utf-8") as f:
                    w = csv.writer(f)
                    if novo:
                        w.writerow(["data_hora", "alvo", "latencia_ms"])
                    for n, ms in zip(nomes, res):
                        w.writerow([quando, n, "" if ms is None else ms])
            except OSError:
                pass
            acompanhar(dict(zip(nomes, res)))
            ult_ciclo[0] = time.time()
            time.sleep(max(0.2, conf("int_ping") - (time.time() - t0)))


# ---------------------------------------------------------------------------
# v4: identificação de aparelhos, segurança, otimização, avisos do Windows
# ---------------------------------------------------------------------------
ocupado = set()
ocupado_lock = threading.Lock()
ARQ_REL = os.path.join(BASE, "Relatorio da rede.html")
ARQ_REL_OP = os.path.join(BASE, "Relatorio para a operadora.html")
ARQ_DIAG = os.path.join(BASE, "Diagnostico da Sentinela.txt")
seg = {"itens": [], "nota": None, "quando": None, "rodando": False}
otim = {"canais": None, "dns": None, "carga": None, "rot_carga": None, "rodando": [], "trafego": None, "wifi_det": {}}
atualiz = {"nova": None, "url": "", "notas": "", "checado": None, "erro": "", "falha": ""}
ssdp_cache = {"t": 0, "dados": {}}
net_ant = [None]


FERR_DE = {"trace": "trace", "conex": "conex", "cfgrede": "rede", "dnsq": "dns", "mtu": "mtu", "nat": "nat",
           "porta": "porta", "cert": "cert", "wol": "wol", "canais": "wifi"}


def em_fundo(chave, f, *a):
    """Roda f(*a) numa thread, no máximo uma de cada tipo por vez. Devolve False se já estava rodando."""
    with ocupado_lock:
        if chave in ocupado:
            return False
        ocupado.add(chave)
        otim["rodando"] = sorted(ocupado)

    def corpo():
        try:
            f(*a)
        except Exception as e:
            log("sistema", f"Erro em {chave}: {str(e)[:80]}")
            k = FERR_DE.get(chave)
            if k:
                # nunca deixa a tela com o resultado antigo (ou vazia) quando a ferramenta quebra: mostra o motivo
                ferr[k] = {"erro": "Esta ferramenta falhou por um erro inesperado. O erro ficou anotado no Registro. Tente de novo; se repetir, use \"Gerar relatório de diagnóstico\" nas Configurações.", "quando": agora()}
        finally:
            with ocupado_lock:
                ocupado.discard(chave)
                otim["rodando"] = sorted(ocupado)
    threading.Thread(target=corpo, daemon=True).start()
    return True


def ps(cmd, t=25):
    """Roda um comando PowerShell e devolve o texto em UTF-8 (vazio fora do Windows ou se falhar)."""
    if not WIN:
        return ""
    try:
        b = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command",
                            "[Console]::OutputEncoding=[Text.Encoding]::UTF8;" + cmd],
                           capture_output=True, timeout=t, creationflags=SEM_JANELA).stdout
        return b.decode("utf-8", "ignore")
    except (subprocess.TimeoutExpired, OSError):
        return ""


SID_ADMIN, SID_SISTEMA = "S-1-5-32-544", "S-1-5-18"
GRUPOS_ABERTOS = ("BUILTIN\\Users", "BUILTIN\\Usuários", "Everyone", "Todos", "NT AUTHORITY\\Authenticated Users", "NT AUTHORITY\\Usuários Autenticados",
                  "BUILTIN\\Convidados", "BUILTIN\\Guests")


def acl_aberta(texto):
    """Diz se a saída do 'icacls <pasta>' mostra acesso para grupos comuns (Usuários, Todos...). Função pura, testável em qualquer sistema."""
    t = (texto or "").lower()
    return any(g.lower() in t for g in GRUPOS_ABERTOS)


def sid_usuario_atual():
    """SID da conta do Windows que abriu a Sentinela (vazio se não der para saber)."""
    if not WIN:
        return ""
    try:
        out = subprocess.run(["whoami", "/user", "/fo", "csv", "/nh"], capture_output=True, text=True, timeout=10, creationflags=SEM_JANELA).stdout
        m = re.search(r'"(S-1-5-[0-9-]+)"', out)
        return m.group(1) if m else ""
    except (subprocess.TimeoutExpired, OSError):
        return ""


def proteger_pasta_dados():
    """Deixa a pasta da Sentinela (programa, contas, histórico) acessível só para: quem abriu o programa, Administradores do Windows e o Sistema.
    Usuários comuns do Windows ficam sem acesso. Não precisa de UAC (a pasta é de quem a criou). Devolve True se ficou protegida."""
    if not WIN:
        return False
    sid = sid_usuario_atual()
    if not sid:
        return False  # sem saber quem é o dono, não mexe (para não se trancar para fora)
    try:
        r = subprocess.run(["icacls", BASE, "/inheritance:r", "/grant:r", f"*{sid}:(OI)(CI)F", f"*{SID_ADMIN}:(OI)(CI)F", f"*{SID_SISTEMA}:(OI)(CI)F", "/C", "/Q"],
                           capture_output=True, timeout=30, creationflags=SEM_JANELA)
        return r.returncode == 0
    except (subprocess.TimeoutExpired, OSError):
        return False


def pasta_protegida():
    """None = não dá para saber (fora do Windows ou icacls falhou); True/False = só administradores / aberta para outros."""
    if not WIN:
        return None
    try:
        out = decodificar(subprocess.run(["icacls", BASE], capture_output=True, timeout=15, creationflags=SEM_JANELA).stdout)
    except (subprocess.TimeoutExpired, OSError):
        return None
    return None if not out.strip() else not acl_aberta(out)


SEM_CTRL = re.compile(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]")


def notificar(titulo, texto):
    """Aviso no canto da tela do Windows (balão). O texto vai por variável de ambiente, nunca na linha de comando."""
    if not WIN or not conf("notif_win"):
        return
    titulo, texto = SEM_CTRL.sub(" ", str(titulo)), SEM_CTRL.sub(" ", str(texto))

    def corpo():
        script = ("Add-Type -AssemblyName System.Windows.Forms,System.Drawing;"
                  "$n=New-Object System.Windows.Forms.NotifyIcon;$n.Icon=[System.Drawing.SystemIcons]::Information;"
                  "$n.Visible=$true;$n.ShowBalloonTip(8000,$env:PAINEL_T,$env:PAINEL_X,'Info');"
                  "Start-Sleep -Seconds 9;$n.Dispose()")
        try:
            subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command", script], timeout=30,
                           creationflags=SEM_JANELA, env={**os.environ, "PAINEL_T": titulo[:60], "PAINEL_X": texto[:250]})
        except (subprocess.TimeoutExpired, OSError, ValueError):
            pass
    threading.Thread(target=corpo, daemon=True).start()


# ---- fabricantes (banco OUI embutido) --------------------------------------
_oui = {}


def carregar_oui(caminho=None):
    caminho = caminho or os.path.join(os.path.dirname(os.path.abspath(__file__)), "fabricantes.bin")
    try:
        with open(caminho, "rb") as f:
            raw = zlib.decompress(f.read())
        n = int.from_bytes(raw[:4], "big")
        nomes = raw[4:4 + n].decode("utf-8").split("\n")
        resto = raw[4 + n:]
        return {int.from_bytes(resto[i:i + 3], "big"): nomes[int.from_bytes(resto[i + 3:i + 5], "big")]
                for i in range(0, len(resto) // 5 * 5, 5)}
    except (OSError, zlib.error, ValueError, IndexError):
        return {}


def privado(mac):
    """Endereço Wi-Fi 'privado' (aleatório): o segundo dígito é 2, 6, a ou e."""
    return bool(re.match(r"^[0-9a-f][26ae]-", mac or ""))


def fabricante(mac):
    if not re.match(r"^([0-9a-f]{2}-){5}[0-9a-f]{2}\Z", mac or "") or privado(mac):
        return ""
    return _oui.get(int(mac[:8].replace("-", ""), 16), "")


# ---- sondagens: NetBIOS, mDNS, SSDP/UPnP, portas, página web ---------------
NB_REQ = b"\x13\x37\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x20CKAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\x00\x00\x21\x00\x01"


def ler_nbstat(r):
    """Nome NetBIOS (o que o Windows mostra) a partir da resposta a um pedido NBSTAT."""
    try:
        i = 14 if r[12] & 0xC0 == 0xC0 else 12 + 34
        i += 10
        n = r[i]
        i += 1
        for _ in range(n):
            nome, suf, flags = r[i:i + 15], r[i + 15], int.from_bytes(r[i + 16:i + 18], "big")
            i += 18
            if suf == 0 and not flags & 0x8000:
                return re.sub(r"[^\w-]", "", nome.decode("ascii", "ignore").strip())[:40]
    except IndexError:
        pass
    return ""


def montar_dns(nome, tipo=1, id_=None, qu=False):
    id_ = secrets.randbits(16) if id_ is None else id_
    corpo = b"".join(bytes([len(p)]) + p.encode("ascii") for p in nome.strip(".").split(".")) + b"\x00"
    return (id_.to_bytes(2, "big") + b"\x01\x00\x00\x01\x00\x00\x00\x00\x00\x00" + corpo
            + tipo.to_bytes(2, "big") + (b"\x80\x01" if qu else b"\x00\x01"))


def _nome_dns(r, i, prof=0):
    """Lê um nome DNS (com compressão) e devolve (nome, posição seguinte)."""
    partes, fim, saltos = [], None, 0
    while True:
        n = r[i]
        if n == 0:
            i += 1
            break
        if n & 0xC0 == 0xC0:
            if fim is None:
                fim = i + 2
            i = ((n & 0x3F) << 8) | r[i + 1]
            saltos += 1
            if saltos > 10:
                raise IndexError
            continue
        partes.append(r[i + 1:i + 1 + n].decode("utf-8", "ignore"))
        i += 1 + n
    return ".".join(partes), (fim if fim is not None else i)


def ler_resposta_dns(r, id_=None):
    """(rcode, [respostas]) de uma resposta DNS. Cada resposta é (tipo, texto). None se o pacote é inválido."""
    try:
        if len(r) < 12 or (id_ is not None and int.from_bytes(r[:2], "big") != id_) or not r[2] & 0x80:
            return None
        rcode = r[3] & 0x0F
        qd, an = int.from_bytes(r[4:6], "big"), int.from_bytes(r[6:8], "big")
        i = 12
        for _ in range(qd):
            _, i = _nome_dns(r, i)
            i += 4
        saida = []
        for _ in range(an):
            _, i = _nome_dns(r, i)
            tipo, rdl = int.from_bytes(r[i:i + 2], "big"), int.from_bytes(r[i + 8:i + 10], "big")
            i += 10
            if tipo == 12:
                saida.append((tipo, _nome_dns(r, i)[0]))
            elif tipo == 1 and rdl == 4:
                saida.append((tipo, ".".join(str(b) for b in r[i:i + 4])))
            i += rdl
        return rcode, saida
    except (IndexError, ValueError):
        return None


TIPOS_DNS = {"A": 1, "NS": 2, "CNAME": 5, "PTR": 12, "MX": 15, "TXT": 16, "AAAA": 28, "SRV": 33}
RCODES_DNS = {0: "Respondeu normalmente", 1: "Consulta mal formada", 2: "O servidor DNS falhou", 3: "Esse nome não existe", 5: "O servidor recusou responder"}
DNS_NOME_OK = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9_-]{0,62}(?:\.[A-Za-z0-9_-]{1,63}){0,12}\.?\Z")


def ler_dns_completo(r, id_=None):
    """Lê uma resposta DNS inteira: {rcode, truncada, respostas:[{tipo, texto, ttl}]}. None se o pacote é inválido. Função pura."""
    nomes = {v: k for k, v in TIPOS_DNS.items()}
    try:
        if len(r) < 12 or (id_ is not None and int.from_bytes(r[:2], "big") != id_) or not r[2] & 0x80:
            return None
        qd, an = int.from_bytes(r[4:6], "big"), int.from_bytes(r[6:8], "big")
        i, saida = 12, []
        for _ in range(qd):
            _, i = _nome_dns(r, i)
            i += 4
        for _ in range(min(an, 40)):
            _, i = _nome_dns(r, i)
            tipo, ttl, rdl = int.from_bytes(r[i:i + 2], "big"), int.from_bytes(r[i + 4:i + 8], "big"), int.from_bytes(r[i + 8:i + 10], "big")
            i += 10
            d = r[i:i + rdl]
            if len(d) < rdl:
                break
            txt = None
            if tipo == 1 and rdl == 4:
                txt = ".".join(str(b) for b in d)
            elif tipo == 28 and rdl == 16:
                txt = str(ipaddress.IPv6Address(bytes(d)))
            elif tipo in (2, 5, 12):
                txt = _nome_dns(r, i)[0]
            elif tipo == 15 and rdl >= 3:
                txt = f"prioridade {int.from_bytes(d[:2], 'big')}: {_nome_dns(r, i + 2)[0]}"
            elif tipo == 33 and rdl >= 7:
                txt = f"prioridade {int.from_bytes(d[:2], 'big')}, peso {int.from_bytes(d[2:4], 'big')}, porta {int.from_bytes(d[4:6], 'big')}: {_nome_dns(r, i + 6)[0]}"
            elif tipo == 16:
                partes, k = [], 0
                while k < len(d):
                    n = d[k]
                    partes.append(bytes(d[k + 1:k + 1 + n]).decode("utf-8", "replace"))
                    k += 1 + n
                txt = "".join(partes)
            if txt is not None:
                saida.append({"tipo": nomes.get(tipo, str(tipo)), "texto": SEM_CTRL.sub(" ", txt)[:300], "ttl": ttl})
            i += rdl
        return {"rcode": r[3] & 0x0F, "truncada": bool(r[2] & 2), "respostas": saida}
    except (IndexError, ValueError, UnicodeError):
        return None


def consultar_dns(nome, tipo, servidor):
    """Pergunta direto a um servidor DNS e guarda a resposta em ferr['dns'] (aba Ferramentas)."""
    q = {"nome": str(nome)[:100], "tipo": tipo, "servidor": str(servidor)[:45], "quando": agora()}
    try:
        ip_srv = ipaddress.ip_address(servidor)
        if ip_srv.version != 4 or ip_srv.is_multicast or ip_srv.is_unspecified or ip_srv.is_loopback:
            raise ValueError
    except ValueError:
        ferr["dns"] = dict(q, erro="Endereço do servidor DNS inválido (use um IPv4, como 1.1.1.1).")
        return
    nm = str(nome).strip()
    if tipo == "PTR":
        try:
            a = ipaddress.ip_address(nm)
            nm = a.reverse_pointer if a.version == 4 else ""
        except ValueError:
            nm = ""
        if not nm:
            ferr["dns"] = dict(q, erro="Para PTR digite um endereço IPv4 (exemplo: 8.8.8.8).")
            return
    if tipo not in TIPOS_DNS or not DNS_NOME_OK.match(nm) or len(nm) > 253:
        ferr["dns"] = dict(q, erro="Nome inválido. Use um nome como exemplo.com.br.")
        return
    id_ = secrets.randbits(16)
    t0 = time.time()
    pk = montar_dns(nm, TIPOS_DNS[tipo], id_)
    r = ler_dns_completo(udp(str(ip_srv), 53, pk, 3.0, 4096), id_) or ler_dns_completo(udp(str(ip_srv), 53, pk, 3.0, 4096), id_)
    ms = max(1, round((time.time() - t0) * 1000))
    if not r:
        ferr["dns"] = dict(q, erro="O servidor DNS não respondeu em 3 segundos (ou o endereço não é um servidor DNS).")
        return
    ferr["dns"] = dict(q, erro="", ms=ms, rcode=RCODES_DNS.get(r["rcode"], f"Código {r['rcode']}"), ok=r["rcode"] == 0, truncada=r["truncada"], respostas=r["respostas"])
    log("seguranca", f"Consulta DNS {tipo} {nm[:60]} em {servidor}.")


def udp(ip, porta, pacote, t=1.0, tam=2048):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.settimeout(t)
    try:
        s.sendto(pacote, (ip, porta))
        return s.recvfrom(tam)[0]
    except OSError:
        return b""
    finally:
        s.close()


def sonda_nbstat(ip):
    return ler_nbstat(udp(ip, 137, NB_REQ, 0.8))


def sonda_mdns(ip):
    """Pergunta ao próprio aparelho (mDNS unicast) qual é o nome dele, ex.: Sala-TV.local."""
    ptr = ".".join(reversed(ip.split("."))) + ".in-addr.arpa"
    r = ler_resposta_dns(udp(ip, 5353, montar_dns(ptr, 12, 0, True), 1.0))
    if r:
        for tipo, txt in r[1]:
            if tipo == 12:
                return re.sub(r"[^\w-]", "", txt.split(".")[0])[:40]
    return ""


def ler_ssdp(texto):
    """Cabeçalhos de uma resposta SSDP em minúsculas."""
    h = {}
    for ln in texto.splitlines()[1:]:
        k, _, v = ln.partition(":")
        if v:
            h[k.strip().lower()] = v.strip()
    return h


def ler_upnp(xml):
    """Nome, fabricante e modelo do aparelho a partir do XML de descrição UPnP (sem interpretar XML)."""
    def campo(t):
        m = re.search(r"<%s>([^<]{1,80})</%s>" % (t, t), xml)
        return re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>&]", "", m.group(1)).strip() if m else ""
    return {"nome": campo("friendlyName"), "fab": campo("manufacturer"), "modelo": campo("modelName")}


def ssdp_descobrir(rede, espera=3.0):
    """Envia um M-SEARCH e coleta {ip: {server, location}} dos aparelhos que respondem."""
    achados = {}
    msg = ("M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\nMX: 2\r\nST: ssdp:all\r\n\r\n").encode()
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.settimeout(0.5)
        s.sendto(msg, ("239.255.255.250", 1900))
        fim = time.time() + espera
        while time.time() < fim:
            try:
                dados, (ip, _) = s.recvfrom(4096)
            except socket.timeout:
                continue
            if ipaddress.ip_address(ip) in rede:
                h = ler_ssdp(dados.decode("utf-8", "ignore"))
                achados.setdefault(ip, {}).update({k: h[k][:120] for k in ("server", "location") if k in h})
    except (OSError, ValueError):
        pass
    finally:
        s.close()
    return achados


class _SemRedirecionar(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None  # um aparelho da rede não manda a Sentinela buscar outro endereço


_abrir_lan = urllib.request.build_opener(urllib.request.ProxyHandler({}), _SemRedirecionar).open


def baixar_descricao(ip, location):
    """Baixa o XML de descrição UPnP, só se ele estiver no próprio aparelho (mesmo IP) e for http."""
    u = urlsplit(location or "")
    if u.scheme != "http" or u.hostname != ip or (u.port or 80) not in range(1, 65536):
        return {}
    try:
        with _abrir_lan(urllib.request.Request(location, headers=UA), timeout=2) as f:
            return ler_upnp(f.read(65536).decode("utf-8", "ignore"))
    except Exception:
        return {}


PORTAS = {21: "FTP", 22: "SSH", 23: "Telnet", 53: "DNS", 80: "Web", 139: "NetBIOS", 443: "Web seguro", 445: "Arquivos (SMB)",
          548: "Arquivos Apple", 554: "Câmera (RTSP)", 631: "Impressão", 1883: "MQTT", 3000: "webOS", 3389: "Área remota (RDP)",
          5555: "ADB", 5900: "VNC", 7000: "AirPlay", 8001: "Samsung TV", 8008: "Chromecast", 8009: "Chromecast",
          8060: "Roku", 8080: "Web alternativa", 9100: "Impressão", 62078: "iPhone/iPad"}


def sonda_portas(ip):
    def um(p):
        try:
            socket.create_connection((ip, p), timeout=0.5).close()
            return p
        except OSError:
            return None
    with ThreadPoolExecutor(max_workers=len(PORTAS)) as ex:
        return sorted(p for p in ex.map(um, PORTAS) if p)


def ler_titulo(html, cab_server=""):
    m = re.search(r"<title[^>]*>([^<]{1,80})", html, re.I)
    t = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>&\"']", "", m.group(1)).strip() if m else ""
    return t[:60] or re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>&\"']", "", cab_server)[:40]


def sonda_web(ip, portas):
    if 80 not in portas:
        return ""
    try:
        with _abrir_lan(urllib.request.Request(f"http://{ip}/", headers=UA), timeout=2) as f:
            return ler_titulo(f.read(8192).decode("utf-8", "ignore"), f.headers.get("Server", ""))
    except Exception as e:
        cab = getattr(e, "headers", None)
        return ler_titulo("", cab.get("Server", "") if cab else "")


TIPOS_PT = {"roteador": "Roteador", "rede": "Equipamento de rede", "celular": "Celular ou tablet", "computador": "Computador",
            "tv": "TV ou streaming", "impressora": "Impressora", "camera": "Câmera", "console": "Videogame",
            "assistente": "Caixa de som inteligente", "iot": "Dispositivo inteligente", "armazenamento": "Armazenamento (NAS)",
            "outro": "Não identificado"}
# (fabricante em minúsculas contém ...) -> tipo
FAB_TIPO = [
    (("hikvision", "dahua", "reolink", "foscam", "ezviz", "imou", "axis comm", "wyze", "amcrest", "vivotek"), "camera"),
    (("nintendo", "sony interactive"), "console"),
    (("espressif", "tuya", "shelly", "itead", "sonoff", "hangzhou", "yeelight", "broadlink", "philips lighting", "signify",
      "ecobee", "nest labs", "sengled", "lifx", "meross", "smartthings"), "iot"),
    (("roku", "vizio", "tcl", "hisense", "skyworth", "chromecast", "arcadyan"), "tv"),
    (("epson", "brother", "lexmark", "xerox", "ricoh", "kyocera", "canon", "konica"), "impressora"),
    (("synology", "qnap", "western digital", "buffalo"), "armazenamento"),
    (("tp-link", "d-link", "netgear", "intelbras", "ubiquiti", "mikrotik", "zyxel", "tenda", "cisco", "aruba", "huawei technologies",
      "zte", "mercusys", "linksys", "fiberhome", "multilaser", "technicolor", "sagemcom", "askey", "ruijie", "eero"), "rede"),
    (("apple",), "apple"),
    (("samsung", "xiaomi", "oneplus", "oppo", "vivo", "realme", "motorola", "honor", "nothing", "murata", "fn-link"), "celular"),
    (("dell", "lenovo", "asustek", "giga-byte", "micro-star", "intel", "liteon", "azurewave", "microsoft", "raspberry", "realtek",
      "hon hai", "foxconn", "compal", "quanta", "pegatron", "acer", "msi", "hewlett", "hp inc", "gigabyte", "wistron", "inventec",
      "mediatek", "qualcomm", "broadcom"), "computador"),
]


def classificar(d, gateway=False):
    """(tipo, motivo curto) de um aparelho, usando o que se sabe dele. Sempre devolve algum tipo."""
    if d.get("tipo_manual") in TIPOS_PT:
        return d["tipo_manual"], "definido por você"
    if d.get("meu"):
        return "computador", "este computador"
    if gateway:
        return "roteador", "é o gateway"
    ap = tipo_aprendido(d)
    if ap in TIPOS_PT:
        return ap, "aprendido com sua correção"
    fab = (d.get("fab") or d.get("upnp_fab") or "").lower()
    nome = " ".join([d.get("nome") or "", d.get("host") or "", d.get("nb") or "", d.get("mdns") or "",
                     d.get("upnp_nome") or "", d.get("modelo") or ""]).lower()
    portas = set(d.get("portas") or [])
    srv = (d.get("ssdp_server") or "").lower()
    if re.search(r"iphone|ipad|galaxy|android|pixel|redmi|xiaomi|poco|moto|oneplus|huawei|honor|\bsm-|celular|phone", nome):
        return "celular", "pelo nome"
    if re.search(r"macbook|imac|desktop|laptop|notebook|\bpc\b|-pc|pc-|ideapad|thinkpad|inspiron|vivobook|windows", nome):
        return "computador", "pelo nome"
    if re.search(r"\btv\b|^tv|-tv|tv-|roku|chromecast|firestick|fire-tv|bravia|webos|tizen|apple-?tv|androidtv|shield", nome):
        return "tv", "pelo nome"
    if re.search(r"echo|alexa|google-?home|nest-?(mini|audio|hub)|homepod|sonos", nome):
        return "assistente", "pelo nome"
    if re.search(r"impress|print|laserjet|deskjet|officejet|epson|brother|canon|pixma", nome):
        return "impressora", "pelo nome"
    if re.search(r"xbox|playstation|ps[345]|nintendo|switch", nome):
        return "console", "pelo nome"
    if portas & {8008, 8009, 8060, 8001, 3000} or "dlna" in srv and "tv" in nome:
        return "tv", "portas de TV/streaming"
    if portas & {631, 9100}:
        return "impressora", "portas de impressão"
    if 554 in portas:
        return "camera", "porta de vídeo (RTSP)"
    if 62078 in portas:
        return "celular", "sincronização de iPhone/iPad"
    if portas & {3389, 445, 139} and not portas & {631, 9100}:
        return "computador", "compartilhamento do Windows"
    for chaves, tipo in FAB_TIPO:
        if any(c in fab for c in chaves):
            if tipo == "apple":
                if portas & {7000} and not portas & {62078}:
                    return "tv", "Apple com AirPlay"
                return "celular", "fabricante Apple"
            if tipo == "rede" and 80 not in portas and 443 not in portas:
                return "iot", "fabricante de equipamento de rede"
            return tipo, "pelo fabricante"
    if privado(d.get("mac_real") or ""):
        return "celular", "endereço Wi-Fi privado (provável)"
    return "outro", "sem informações suficientes"


NOMES_GENERICOS = {"iphone", "ipad", "android", "localhost", "unknown", "host", "device", "phone", "galaxy", "wifi", "espressif", "tablet", "admin", "guest"}


GRUPO_MAX = 24


def limpar_grupo(txt):
    """Nome de grupo/etiqueta: sem caracteres de controle, espaços repetidos juntos, até 24 letras. Função pura."""
    return re.sub(r"\s+", " ", re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069\x7f<>]", "", str(txt or ""))).strip()[:GRUPO_MAX]


def linha_aparelho(d, texto, t=None):
    """Guarda um fato na linha do tempo do aparelho (renomeado, endereço mudou, grupo...), no máximo 60. Função pura."""
    h = d.setdefault("linha", [])
    h.append([int(t if t is not None else time.time()), str(texto)[:120]])
    del h[:-60]


def montar_linha(d):
    """Junta entradas/saídas da rede com os outros fatos, do mais novo para o mais antigo. Função pura."""
    ev = [(int(x[0]), "Entrou na rede" if x[1] else "Saiu da rede") for x in (d.get("pres") or []) if isinstance(x, (list, tuple)) and len(x) == 2 and isinstance(x[0], (int, float))]
    ev += [(int(x[0]), str(x[1])) for x in (d.get("linha") or []) if isinstance(x, (list, tuple)) and len(x) == 2 and isinstance(x[0], (int, float))]
    ev.sort(key=lambda p: p[0], reverse=True)
    return [{"t": time.strftime("%d/%m %H:%M", time.localtime(t)), "txt": x} for t, x in ev[:40]]


def checar_vigia(d, t):
    """Aparelho vigiado: devolve 'sumiu' (uma vez, quando passa do tempo fora da rede), 'voltou' ou None. Função pura (mexe só em vigia_av)."""
    if not d.get("vigiar"):
        d.pop("vigia_av", None)
        return None
    if d.get("online"):
        if d.get("vigia_av"):
            d.pop("vigia_av", None)
            return "voltou"
        return None
    h = d.get("pres") or []
    if not h or h[-1][1] != 0:
        return None
    desde = h[-1][0]
    try:
        lim = int(d.get("vigia_min", 10)) * 60
    except (TypeError, ValueError):
        lim = 600
    if t - desde >= lim and d.get("vigia_av") != desde:
        d["vigia_av"] = desde
        return "sumiu"
    return None


def deve_alertar_desconhecido(d, t, inv):
    """No modo inventário, avisa quando um aparelho que não é confiável entra na rede (no máximo 1 aviso por hora por aparelho)."""
    if not inv or d.get("conf") or d.get("meu") or d.get("intruso"):
        return False
    if t - d.get("desc_av", 0) < 3600:
        return False
    d["desc_av"] = t
    return True


ARQ_USO = os.path.join(BASE, "uso.json")
uso = {"dia": "", "rx": 0, "tx": 0, "pico_rx": 0.0, "pico_tx": 0.0, "ult": None}
uso_hist = deque(maxlen=60)
uso_lock = threading.Lock()


def parse_netstat(txt):
    """Lê a linha 'Bytes  recebidos  enviados' do 'netstat -e' do Windows. Função pura."""
    for ln in (txt or "").splitlines():
        m = re.match(r"^\s*Bytes\s+(\d+)\s+(\d+)\s*$", ln, re.I)
        if m:
            return int(m.group(1)), int(m.group(2))
    return None


def parse_proc_net_dev(txt):
    """Soma recebidos e enviados de todas as placas (menos 'lo') no formato do Linux. Função pura."""
    rx = tx = 0
    achou = False
    for ln in (txt or "").splitlines()[2:]:
        nome, _, resto = ln.partition(":")
        c = resto.split()
        if len(c) < 9 or nome.strip() == "lo":
            continue
        try:
            rx += int(c[0]); tx += int(c[8]); achou = True
        except ValueError:
            continue
    return (rx, tx) if achou else None


def ler_contadores():
    try:
        if WIN:
            out = decodificar(subprocess.run(["netstat", "-e"], capture_output=True, timeout=8, creationflags=SEM_JANELA).stdout)
            return parse_netstat(out)
        with open("/proc/net/dev", encoding="utf-8", errors="ignore") as f:
            return parse_proc_net_dev(f.read())
    except (OSError, subprocess.TimeoutExpired):
        return None


def acumular_uso(est, hist, t, rx, tx, dia):
    """Soma o que passou desde a leitura anterior no total do dia e guarda a velocidade. Contador que volta atrás (reinício, troca de placa) é ignorado. Função pura."""
    if est["dia"] != dia:
        est.update(dia=dia, rx=0, tx=0, pico_rx=0.0, pico_tx=0.0)
    ult = est.get("ult")
    est["ult"] = (t, rx, tx)
    if not ult:
        return None
    dt, drx, dtx = t - ult[0], rx - ult[1], tx - ult[2]
    if dt <= 0 or drx < 0 or dtx < 0:
        return None
    est["rx"] += drx
    est["tx"] += dtx
    v = (drx / dt, dtx / dt)
    if dt <= 30:  # leituras espaçadas (janela fechada) só entram no total, não nos picos
        est["pico_rx"], est["pico_tx"] = max(est["pico_rx"], v[0]), max(est["pico_tx"], v[1])
        hist.append([round(v[0]), round(v[1])])
    return v


def uso_resumo():
    with uso_lock:
        if uso["ult"] is None:
            return {"ok": False}
        return {"ok": True, "hist": [list(x) for x in uso_hist], "data": uso["dia"], "dia": {k: uso[k] for k in ("rx", "tx", "pico_rx", "pico_tx")}}


def loop_uso():
    """Mede o tráfego deste computador: a cada 10 s com a janela aberta e a cada 2 min com ela fechada (o total do dia não se perde, o contador do Windows só cresce)."""
    d0 = ler_json(ARQ_USO, {})
    try:
        if isinstance(d0.get("dia"), str) and all(isinstance(d0.get(k), (int, float)) and 0 <= d0[k] < 1e18 for k in ("rx", "tx", "pico_rx", "pico_tx")):
            uso.update({k: d0[k] for k in ("dia", "rx", "tx", "pico_rx", "pico_tx")})
    except Exception:
        pass
    gravado = time.time()
    while True:
        try:
            c = ler_contadores()
            if c:
                with uso_lock:
                    acumular_uso(uso, uso_hist, time.time(), c[0], c[1], time.strftime("%Y-%m-%d"))
                if time.time() - gravado > 300:
                    gravado = time.time()
                    salvar_json(ARQ_USO, {k: uso[k] for k in ("dia", "rx", "tx", "pico_rx", "pico_tx")})
        except Exception:
            pass
        time.sleep(10 if time.time() - ultimo[0] < 120 else 120)


def registrar_presenca(d, online, t):
    """Guarda só as mudanças de estado (entrou/saiu) de um aparelho, no máximo 40. Função pura."""
    h = d.setdefault("pres", [])
    est = 1 if online else 0
    if not h or h[-1][1] != est:
        h.append([int(t), est])
        del h[:-40]


def situacao_aparelho(d, t):
    """(nível, frase, código) explicando o que está acontecendo com o aparelho agora. Função pura."""
    if d.get("meu"):
        return "ok", "Este computador.", "meu"
    h = d.get("pres") or []
    online = bool(d.get("online"))
    desde = h[-1][0] if h else None
    if not online:
        if desde is None:
            return "info", "Offline.", "offline"
        dur = max(0, t - desde)
        if dur >= 3 * 86400:
            return "info", f"Não aparece há {int(dur // 86400)} dias.", "offline"
        return "info", f"Offline há {fmt_dur(dur)}" + (f" (visto pela última vez às {d['ultima'][11:16]})." if d.get("ultima") else "."), "offline"
    trocas = sum(1 for x, _ in h[1:] if t - x <= 3600)
    lat = d.get("lat")
    lh = [x for x in (d.get("lat_hist") or []) if x is not None]
    tempo = f"Online há {fmt_dur(max(0, t - desde))}. " if desde is not None and len(h) > 1 else "Online. "
    if trocas >= 4:
        return "aviso", f"Está entrando e saindo da rede ({trocas} mudanças na última hora). Costuma ser sinal Wi-Fi fraco, economia de energia do aparelho ou roteador sobrecarregado.", "instavel"
    if lat is not None and lat >= 150:
        return "aviso", tempo + f"Responde devagar ({lat} ms): sinal fraco ou rede ocupada.", "lento"
    if lat is None and lh:
        return "info", tempo + "Parou de responder a ping, mas continua na rede.", "mudo"
    if lat is None:
        return "ok", tempo + "Não responde a ping (normal em muitos celulares e TVs); a presença é confirmada pela rede.", "ok"
    return "ok", tempo + f"Resposta em {lat} ms.", "ok"


def confianca_tipo(motivo):
    """Quanto dá para confiar no tipo escolhido: alta, media ou baixa. Função pura."""
    m = motivo or ""
    if m in ("definido por você", "este computador", "é o gateway", "aprendido com sua correção", "pelo nome"):
        return "alta"
    if m.startswith(("portas", "porta de", "sincronização", "compartilhamento", "Apple com")):
        return "media"
    return "baixa"


def chave_nome(d):
    """Só as letras do nome de rede do aparelho (sem números), para reconhecer 'parecidos'. Vazio se for curto ou genérico."""
    for k in ("mdns", "nb", "host", "upnp_nome"):
        n = re.sub(r"[^a-z]+", "", (d.get(k) or "").lower().split(".")[0])
        if len(n) >= 5 and n not in NOMES_GENERICOS:
            return n
    return ""


def assinatura(d):
    return {"fab": (d.get("fab") or d.get("upnp_fab") or "").lower()[:60],
            "portas": sorted({p for p in (d.get("portas") or []) if isinstance(p, int)})[:20], "nome": chave_nome(d)}


def casa_assinatura(a, b):
    if a.get("nome") and a.get("nome") == b.get("nome"):
        return True
    return bool(a.get("fab") and a.get("portas") and a.get("fab") == b.get("fab") and a.get("portas") == b.get("portas"))


def limpar_aprendido(lst):
    out = []
    for r in lst if isinstance(lst, list) else []:
        if not isinstance(r, dict) or r.get("tipo") not in TIPOS_PT:
            continue
        portas = [p for p in (r.get("portas") or []) if isinstance(p, int) and not isinstance(p, bool)][:20] if isinstance(r.get("portas"), list) else []
        out.append({"tipo": r["tipo"], "fab": str(r.get("fab") or "")[:60], "portas": portas, "nome": str(r.get("nome") or "")[:40]})
    return out[-60:]


def tipo_aprendido(d):
    a = assinatura(d)
    if not (a["nome"] or (a["fab"] and a["portas"])):
        return None
    for r in limpar_aprendido(cfg.get("aprendido")):
        if casa_assinatura(a, r):
            return r["tipo"]
    return None


def aprender_tipo(d, tipo):
    """Guarda (ou, com tipo vazio, esquece) a correção do usuário para reconhecer aparelhos parecidos. True se mudou algo."""
    a = assinatura(d)
    if not (a["nome"] or (a["fab"] and a["portas"])):
        return False
    antes = limpar_aprendido(cfg.get("aprendido"))
    novo = [r for r in antes if not casa_assinatura(a, r)]
    if tipo in TIPOS_PT:
        novo.append(dict(a, tipo=tipo))
    cfg["aprendido"] = novo[-60:]
    return cfg["aprendido"] != antes


def _norm_nome(n):
    n = (n or "").lower().strip().split(".")[0]
    return n if len(n) >= 4 and n not in NOMES_GENERICOS else ""


def casar_privado(nomes, cands):
    """Descobre se um aparelho 'novo' com endereço privado é um conhecido que trocou de endereço.
    nomes: nomes de rede do aparelho novo; cands: {mac: dados} de privados que sumiram. Só vale se houver exatamente um candidato."""
    ns = {x for x in (_norm_nome(n) for n in nomes) if x}
    if not ns:
        return None
    achou = [m for m, d in cands.items() if ns & {x for x in (_norm_nome(d.get(k)) for k in ("mdns", "nb", "host", "upnp_nome")) if x}]
    return achou[0] if len(achou) == 1 else None


def fundir_privado(disp_, novo, ip, antigo, quando):
    """Passa o histórico do endereço antigo para o novo e remove o antigo. Mexe em disp_; chamar com o lock."""
    velho = disp_.pop(antigo)
    r = {"ip": ip, "primeira": velho.get("primeira", quando), "novo": bool(velho.get("novo")), "nome": velho.get("nome", ""),
         "macs_antigos": (list(velho.get("macs_antigos") or []) + [antigo])[-5:]}
    for k in ("tipo_manual", "intruso", "host", "nb", "mdns", "upnp_nome"):
        if velho.get(k):
            r[k] = velho[k]
    disp_[novo] = r
    return r


def identificar(mac, ip, ssdp):
    """Junta tudo o que dá para descobrir de um aparelho. Chamado em threads, sem travar o lock."""
    r = {"nb": sonda_nbstat(ip), "mdns": sonda_mdns(ip)}
    r["portas"] = sonda_portas(ip)
    r["web"] = sonda_web(ip, r["portas"])
    s = ssdp.get(ip) or {}
    r["ssdp_server"] = s.get("server", "")
    up = baixar_descricao(ip, s.get("location")) if s.get("location") else {}
    r["upnp_nome"], r["upnp_fab"], r["modelo"] = up.get("nome", ""), up.get("fab", ""), up.get("modelo", "")
    return r


@resiliente
def loop_ident():
    """Descobre fabricante, tipo, nome e portas de cada aparelho. Cada um é refeito a cada 6 horas."""
    while True:
        time.sleep(8)
        if not varrer_liberado():
            continue
        with lock:
            gw = info["gateway"]
            fila = [(m, d["ip"]) for m, d in disp.items()
                    if m != "este-pc" and d.get("online") and time.time() - d.get("ident_t", 0) > 6 * 3600]
        if not fila:
            time.sleep(10)
            continue
        if time.time() - ssdp_cache["t"] > 300 and info.get("rede"):
            ssdp_cache["dados"] = ssdp_descobrir(ipaddress.ip_network(info["rede"]))
            ssdp_cache["t"] = time.time()
        with ThreadPoolExecutor(max_workers=6) as ex:
            res = list(ex.map(lambda x: identificar(x[0], x[1], ssdp_cache["dados"]), fila))
        with lock:
            for (m, ip), r in zip(fila, res):
                if m in disp:
                    d = disp[m]
                    novas = (set(r["portas"]) - set(d.get("portas") or [])) & set(PORTAS_RUINS) if d.get("ident_t") else set()
                    if novas:
                        txt = f"{d.get('nome') or ip} abriu uma porta de risco: " + ", ".join(f"{p} ({PORTAS_RUINS[p]})" for p in sorted(novas)) + "."
                        log("seguranca", txt)
                        avisar(txt, "seguranca")
                    d.update(r)
                    d["ident_t"] = time.time()
                    d["fab"] = fabricante(m)
                    d["mac_real"] = m
                    d["tipo"], d["tipo_motivo"] = classificar(d, ip == gw)
            salvar_disp()


# ---- segurança ---------------------------------------------------------------
DNS_CONHECIDOS = {"1.1.1.1", "1.0.0.1", "8.8.8.8", "8.8.4.4", "9.9.9.9", "149.112.112.112", "208.67.222.222", "208.67.220.220",
                  "94.140.14.14", "94.140.15.15", "76.76.2.0", "76.76.10.0"}
PORTAS_RUINS = {23: "Telnet (sem criptografia)", 21: "FTP (sem criptografia)", 5900: "VNC (controle remoto)",
                3389: "Área de trabalho remota", 5555: "Depuração Android (ADB)"}


def ler_wifi_seg(texto):
    """(autenticação, criptografia, canal, tipo de rádio) da conexão Wi-Fi atual, em 'netsh wlan show interfaces'."""
    def c(rx):
        m = re.search(rx, texto, re.M | re.I)
        return m.group(1).strip() if m else ""
    canal = c(r"^\s*(?:Canal|Channel)\s*:\s*(\d+)")
    return (c(r"^\s*(?:Autentica\S*|Authentication)\s*:\s*(.+)$"), c(r"^\s*(?:Criptografia|Cipher)\s*:\s*(.+)$"),
            int(canal) if canal else None, c(r"^\s*(?:Tipo de r\S*dio|Radio type)\s*:\s*(.+)$"))


def ler_netstat(texto):
    """Portas TCP abertas para a rede neste computador (as que escutam em 0.0.0.0 ou [::])."""
    portas = set()
    for m in re.finditer(r"^\s*TCP\s+(?:0\.0\.0\.0|\[::\]):(\d+)\s+\S+\s+(?:LISTENING|OUVINDO|ESCUTANDO)\s+\d+", texto, re.M | re.I):
        portas.add(int(m.group(1)))
    return sorted(portas)


def ler_arp_pares(texto, rede):
    """[(ip, mac)] de 'arp -a', sem perder aparelhos que usam o mesmo endereço físico para vários IPs."""
    pares = []
    for ip, mac in re.findall(r"(\d+\.\d+\.\d+\.\d+)\s+([0-9a-f]{2}(?:[-:][0-9a-f]{2}){5})", texto, re.I):
        mac = mac.lower().replace(":", "-")
        try:
            a = ipaddress.ip_address(ip)
        except ValueError:
            continue
        if (mac not in ("ff-ff-ff-ff-ff-ff", "00-00-00-00-00-00") and not mac.startswith("01-00-5e")
                and a in rede and a not in (rede.broadcast_address, rede.network_address)):
            pares.append((ip, mac))
    return pares


def suspeita_arp(pares, gw, gw_mac_antigo):
    """Sinais de ataque na rede: o 'roteador' mudou de endereço físico, ou outro aparelho responde pelo IP do roteador."""
    mac_gw = next((m for i, m in pares if i == gw), None)
    if not mac_gw:
        return None, False, ""
    outros = [i for i, m in pares if m == mac_gw and i != gw]
    if outros:
        return mac_gw, True, f"O mesmo aparelho responde pelo roteador ({gw}) e por {outros[0]}."
    if gw_mac_antigo and gw_mac_antigo != mac_gw:
        return mac_gw, True, "O endereço físico do roteador mudou. Pode ser troca de equipamento ou um ataque."
    return mac_gw, False, ""


def item(nivel, titulo, detalhe, dica=""):
    return {"nivel": nivel, "titulo": titulo, "detalhe": detalhe, "dica": dica}


def avaliar_seguranca(c):
    """Transforma o que foi coletado em uma lista de verificações e uma nota de 0 a 100. Função pura."""
    it = []
    auth = (c.get("wifi_auth") or "").lower()
    if auth:
        cif = (c.get("wifi_cipher") or "").lower()
        if "wpa3" in auth or "sae" in auth:
            it.append(item("ok", "Wi-Fi com WPA3", "Sua rede usa a criptografia mais moderna."))
        elif "wpa2" in auth and "ccmp" in cif or ("wpa2" in auth and not cif):
            it.append(item("ok", "Wi-Fi com WPA2 (AES)", "Criptografia forte. Se o roteador aceitar, WPA3 é ainda melhor."))
        elif "wpa2" in auth:
            it.append(item("aviso", "Wi-Fi com WPA2, mas com criptografia fraca", f"A criptografia em uso é {c.get('wifi_cipher')}.",
                           "No roteador, escolha WPA2 com AES (ou WPA3) e desligue o TKIP."))
        elif "wpa" in auth:
            it.append(item("ruim", "Wi-Fi com WPA antigo", "Esse padrão tem falhas conhecidas.", "No roteador, mude para WPA2/WPA3."))
        elif "wep" in auth or auth in ("open", "aberta", "aberto") or "abert" in auth:
            it.append(item("ruim", "Wi-Fi sem proteção adequada", "Qualquer pessoa por perto pode entrar ou espiar o tráfego.",
                           "No roteador, ative WPA2 ou WPA3 com uma senha longa."))
        else:
            it.append(item("info", "Segurança do Wi-Fi", f"Padrão detectado: {c.get('wifi_auth')}."))
    fw = c.get("firewall")
    if isinstance(fw, dict) and fw:
        off = [n for n, v in fw.items() if v is False]
        it.append(item("ruim", "Firewall do Windows desligado", "Perfil sem proteção: " + ", ".join(off) + ".",
                       "Abra Segurança do Windows > Firewall e proteção de rede e ligue.") if off else
                  item("ok", "Firewall do Windows ligado", "Todos os perfis estão protegidos."))
    df = c.get("defender")
    if isinstance(df, dict):
        if df.get("tempo_real") is False:
            it.append(item("ruim", "Antivírus em tempo real desligado", "O Microsoft Defender não está vigiando agora.",
                           "Abra Segurança do Windows > Proteção contra vírus e ameaças e ligue."))
        elif isinstance(df.get("assinatura_dias"), int) and df["assinatura_dias"] > 7:
            it.append(item("aviso", "Antivírus desatualizado", f"A base de ameaças tem {df['assinatura_dias']} dias.",
                           "Abra o Windows Update e instale as atualizações."))
        elif df.get("tempo_real"):
            it.append(item("ok", "Antivírus ativo e atualizado", "Microsoft Defender protegendo em tempo real."))
    elif c.get("coletou") and df is None:
        it.append(item("info", "Antivírus", "Não consegui ler o estado do Defender (pode haver outro antivírus instalado)."))
    dias = c.get("atualizacao_dias")
    if isinstance(dias, int):
        if dias > 60:
            it.append(item("aviso", "Windows sem atualizações recentes", f"A última atualização instalada tem {dias} dias.",
                           "Abra Configurações > Windows Update e instale o que estiver pendente."))
        else:
            it.append(item("ok", "Windows atualizado", f"Última atualização instalada há {dias} dias."))
    if c.get("rdp") is True:
        it.append(item("aviso", "Área de trabalho remota ligada neste computador", "Quem estiver na sua rede pode tentar entrar.",
                       "Se você não usa, desligue em Configurações > Sistema > Área de Trabalho Remota."))
    abertas = [p for p in (c.get("portas_pc") or []) if p in PORTAS_RUINS]
    if abertas:
        it.append(item("aviso", "Portas sensíveis abertas neste computador", ", ".join(f"{p} ({PORTAS_RUINS[p]})" for p in abertas) + ".",
                       "Feche os programas que usam essas portas se você não precisa deles."))
    elif c.get("portas_pc") is not None and c.get("coletou"):
        it.append(item("ok", "Nenhuma porta sensível aberta neste computador", f"{len(c['portas_pc'])} portas escutando, nenhuma de risco alto."))
    dns = [d for d in (c.get("dns") or []) if IP_RE.match(d)]
    if dns:
        gw = c.get("gateway")
        estranhos = [d for d in dns if d not in DNS_CONHECIDOS and d != gw and not ipaddress.ip_address(d).is_private]
        if estranhos:
            it.append(item("aviso", "DNS desconhecido", "Seu DNS é " + ", ".join(estranhos) + ". Um DNS adulterado pode levar a sites falsos.",
                           "Se você não escolheu esse DNS, troque por 1.1.1.1 ou 8.8.8.8 e confira o roteador."))
        else:
            it.append(item("ok", "DNS confiável", "Servidores: " + ", ".join(dns) + "."))
    if c.get("uac") == 0:
        it.append(item("ruim", "Controle de Conta de Usuário desligado", "Programas podem mudar o sistema sem pedir sua confirmação.",
                       "Abra Configurações de Controle de Conta de Usuário no menu Iniciar e suba o controle."))
    elif c.get("uac") == 1:
        it.append(item("ok", "Controle de Conta de Usuário ligado", "O Windows pede confirmação antes de mudanças no sistema."))
    if c.get("gemea"):
        it.append(item("ruim", "Rede falsa com o mesmo nome da sua", "Há uma rede chamada " + str(c["gemea"])[:40] + ", sem senha, por perto. Pode ser um ponto de acesso falso para roubar dados.",
                       "Não conecte nela. Confira se o seu aparelho está na rede certa e, se não reconhecer, avise quem administra o local."))
    if c.get("bloqueios"):
        it.append(item("aviso" if c["bloqueios"] >= 5 else "info", f"{c['bloqueios']} tentativa(s) suspeita(s) de acessar o painel foram bloqueadas",
                       "Algum programa ou site tentou falar com a Sentinela sem a chave correta. Nada foi alterado.",
                       "Se isso se repetir, feche programas desconhecidos e rode um antivírus."))
    if c.get("senha_dias") is not None or c.get("rot_ok") is not None:
        sd = c.get("senha_dias")
        if sd is None:
            it.append(item("info", "Troca da senha do roteador não registrada", "A Sentinela não sabe quando a senha do Wi-Fi e a do painel do roteador foram trocadas pela última vez.",
                           "Na aba Roteador, gere uma senha forte, troque no roteador e clique em Já troquei."))
        elif sd > 365:
            it.append(item("info", "Senha do roteador antiga", f"A última troca registrada foi há {sd} dias.", "Vale trocar pelo menos uma vez por ano, na aba Roteador."))
        else:
            it.append(item("ok", "Senha do roteador trocada recentemente", f"Última troca registrada há {sd} dias."))
    if c.get("smb1") == 1:
        it.append(item("ruim", "SMBv1 ligado neste computador", "Protocolo antigo de arquivos, usado por vírus como o WannaCry.",
                       "Desligue em Painel de Controle > Programas > Ativar ou desativar recursos do Windows > Suporte a Compartilhamento de Arquivos SMB 1.0."))
    if c.get("upnp_gw"):
        it.append(item("info", "UPnP ligado no roteador", "Programas da sua rede podem abrir portas para a internet sem avisar.",
                       "Se você não usa jogos ou consoles que exigem isso, desligue o UPnP no painel do roteador."))
    if c.get("integridade") == "alterado":
        it.append(item("ruim", "O programa foi modificado depois de instalado", "Os arquivos da Sentinela não são mais os que o instalador gravou.",
                       "Rode o instalador de novo para restaurar. Se você não mexeu, verifique se há algo estranho neste computador."))
    elif c.get("integridade") == "ok":
        it.append(item("ok", "Programa íntegro", "Os arquivos da Sentinela são exatamente os do instalador."))
    if c.get("arp_suspeito"):
        it.append(item("ruim", "Sinal de ataque na rede local (ARP)", c["arp_suspeito"],
                       "Se você não trocou o roteador, desconecte aparelhos desconhecidos e troque a senha do Wi-Fi."))
    devs = c.get("aparelhos") or []
    for d in devs:
        ruins = [p for p in (d.get("portas") or []) if p in (23, 21, 5900, 5555)]
        if ruins:
            nome = d.get("nome") or d.get("host") or d.get("ip")
            it.append(item("aviso", f"{nome} tem portas inseguras abertas",
                           ", ".join(f"{p} ({PORTAS_RUINS[p]})" for p in ruins) + ".",
                           "Atualize o aparelho ou desative esse serviço nas configurações dele."))
    novos = [d for d in devs if d.get("novo")]
    if novos:
        it.append(item("aviso", f"{len(novos)} aparelho(s) novo(s) ainda não confirmado(s)", ", ".join((d.get("nome") or d["ip"]) for d in novos[:5]) + ".",
                       "Em Aparelhos, clique em É meu aparelho nos que você reconhece. Se algum não for seu, troque a senha do Wi-Fi."))
    elif devs:
        it.append(item("ok", "Todos os aparelhos foram confirmados", f"{len(devs)} aparelhos conhecidos na rede."))
    desc = [d for d in devs if d.get("online") and d.get("tipo") == "outro" and not d.get("nome")]
    if desc:
        it.append(item("info", f"{len(desc)} aparelho(s) online sem identificação", ", ".join(d["ip"] for d in desc[:6]) + ".",
                       "Dê um nome a eles em Aparelhos. Se não reconhecer, pode ser intruso."))
    if c.get("roteador_http") and not c.get("roteador_https"):
        it.append(item("info", "Painel do roteador sem HTTPS", "Ao entrar no roteador, a senha trafega sem criptografia dentro da sua rede.",
                       "Entre no painel só de um aparelho confiável e use uma senha forte e única."))
    peso = {"ruim": 22, "aviso": 8}
    nota = max(0, 100 - sum(peso.get(x["nivel"], 0) for x in it)) if it else None
    return it, nota


def coletar_seguranca():
    """Coleta os fatos (Windows) e monta a avaliação. Fora do Windows só avalia o que a rede mostra."""
    c = {"gateway": info["gateway"], "coletou": WIN}
    if WIN:
        c["wifi_auth"], c["wifi_cipher"], c["canal"], c["radio"] = ler_wifi_seg(rodar(["netsh", "wlan", "show", "interfaces"], 6))
        c["portas_pc"] = ler_netstat(rodar(["netstat", "-an", "-p", "tcp"], 15))
        out = ps("$r=@{};"
                 "try{$r.fw=@{};Get-NetFirewallProfile|%{$r.fw[$_.Name]=[bool]$_.Enabled}}catch{};"
                 "try{$m=Get-MpComputerStatus;$r.df=@{tempo_real=[bool]$m.RealTimeProtectionEnabled;assinatura_dias=[int]$m.AntivirusSignatureAge}}catch{};"
                 "try{$r.rdp=((Get-ItemProperty 'HKLM:\\SYSTEM\\CurrentControlSet\\Control\\Terminal Server').fDenyTSConnections -eq 0)}catch{};"
                 "try{$h=Get-HotFix|?{$_.InstalledOn}|sort InstalledOn -Descending|select -First 1;if($h){$r.hf=[int]((Get-Date)-$h.InstalledOn).TotalDays}}catch{};"
                 "try{$r.uac=[int](Get-ItemProperty 'HKLM:\\SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\Policies\\System').EnableLUA}catch{};"
                 "try{$v=(Get-ItemProperty 'HKLM:\\SYSTEM\\CurrentControlSet\\Services\\LanmanServer\\Parameters').SMB1;if($v -ne $null){$r.smb1=[int]$v}}catch{};"
                 "try{$r.dns=@(Get-DnsClientServerAddress -AddressFamily IPv4|%{$_.ServerAddresses}|select -Unique)}catch{};"
                 "$r|ConvertTo-Json -Compress -Depth 4")
        try:
            j = json.loads(out[out.index("{"):out.rindex("}") + 1])
        except ValueError:
            j = {}
        c["firewall"] = j.get("fw") if isinstance(j.get("fw"), dict) else None
        c["defender"] = j.get("df") if isinstance(j.get("df"), dict) else None
        c["rdp"] = j.get("rdp") if isinstance(j.get("rdp"), bool) else None
        c["atualizacao_dias"] = j.get("hf") if isinstance(j.get("hf"), int) else None
        c["smb1"] = j.get("smb1") if isinstance(j.get("smb1"), int) else None
        c["uac"] = j.get("uac") if isinstance(j.get("uac"), int) else None
        d = j.get("dns")
        c["dns"] = [x for x in ([d] if isinstance(d, str) else d or []) if isinstance(x, str)]
    with lock:
        c["aparelhos"] = [{"ip": d["ip"], "nome": d.get("nome"), "host": d.get("host"), "portas": d.get("portas"), "novo": d.get("novo"),
                           "tipo": d.get("tipo"), "online": d.get("online")} for m, d in disp.items() if m != "este-pc"]
        gwd = next((d for d in disp.values() if d["ip"] == info["gateway"]), {})
    c["roteador_http"] = 80 in (gwd.get("portas") or [])
    c["roteador_https"] = 443 in (gwd.get("portas") or [])
    c["arp_suspeito"] = info.get("arp_alerta", "")
    c["integridade"] = info.get("integridade")
    rr = redes_conh.get(perfil["id"], {})
    c["senha_dias"] = dias_desde(rr.get("senha_trocada"))
    c["rot_ok"] = len(rr.get("lista", [])) if rr else None
    c["bloqueios"] = bloq["total"]
    c["gemea"] = otim.get("gemea")
    c["upnp_gw"] = bool(ssdp_cache["dados"].get(info["gateway"]))
    itens, nota = avaliar_seguranca(c)
    with lock:
        seg.update(itens=itens, nota=nota, quando=agora())
    log("seguranca", f"Verificação de segurança: nota {nota}/100, {sum(1 for i in itens if i['nivel'] in ('ruim', 'aviso'))} ponto(s) de atenção.")


@resiliente
def loop_seg():
    time.sleep(40)
    while True:
        em_fundo("seguranca", coletar_seguranca)
        time.sleep(30 * 60)


# ---- otimização: canais Wi-Fi, DNS, bufferbloat, tráfego --------------------
def ler_redes_wifi(texto):
    """[{ssid, bssid, sinal, canal}] das redes vizinhas, a partir de 'netsh wlan show networks mode=bssid'."""
    redes, ssid, auth, vistos = [], "", "", False
    atual = None
    for ln in texto.splitlines():
        m = re.match(r"^\s*SSID\s+\d+\s*:\s*(.*)$", ln)
        if m:
            ssid, auth, vistos = m.group(1).strip(), "", False
            continue
        m = re.match(r"^\s*(?:Autentica\S*|Authentication)\s*:\s*(.+?)\s*$", ln, re.I)
        if m and not vistos:  # a autenticação vem no cabeçalho da rede, antes dos BSSID
            auth = m.group(1)
            continue
        m = re.match(r"^\s*BSSID\s+\d+\s*:\s*([0-9a-fA-F:-]{17})", ln)
        if m:
            vistos = True
            atual = {"ssid": ssid[:32], "auth": auth, "bssid": m.group(1).lower().replace(":", "-"), "sinal": None, "canal": None}
            redes.append(atual)
            continue
        if atual:
            m = re.match(r"^\s*(?:Sinal|Signal)\s*:\s*(\d+)\s*%", ln, re.I)
            if m:
                atual["sinal"] = int(m.group(1))
            m = re.match(r"^\s*(?:Canal|Channel)\s*:\s*(\d+)", ln, re.I)
            if m:
                atual["canal"] = int(m.group(1))
    return [r for r in redes if r["canal"] and r["sinal"] is not None]


def achar_gemea(redes, meu_ssid, meu_bssid, minha_auth):
    """Nome de uma rede com o MESMO nome da sua, sem senha, enquanto a sua tem senha: assinatura de ponto de acesso falso."""
    if not meu_ssid or re.search(r"abert|open|nenhum|none", minha_auth or "", re.I) or not minha_auth:
        return None
    for r in redes:
        if r["ssid"] == meu_ssid and r["bssid"] != meu_bssid and re.search(r"abert|open|wep", r.get("auth", ""), re.I):
            return r["ssid"]
    return None


def analisar_canais(redes, meu_canal, meu_bssid=None):
    """Compara o seu canal com os canais livres. Em 2,4 GHz canais próximos se atrapalham (só 1, 6 e 11 não se sobrepõem)."""
    if not meu_canal:
        return None
    outras = [r for r in redes if r["bssid"] != meu_bssid]
    r = {"meu_canal": meu_canal, "vizinhas": len(outras), "banda": "2,4 GHz" if meu_canal <= 14 else "5 GHz"}
    if meu_canal <= 14:
        def carga(c):
            return sum(x["sinal"] * max(0, 1 - abs(x["canal"] - c) / 5) for x in outras if x["canal"] <= 14)
        pontos = {c: round(carga(c)) for c in (1, 6, 11)}
        pontos[meu_canal] = round(carga(meu_canal))
        melhor = min((1, 6, 11), key=lambda c: (pontos[c], abs(c - meu_canal)))
        r.update(pontos=pontos, melhor=melhor, mesmo=sum(1 for x in outras if x["canal"] == meu_canal))
        agora_, mel = pontos[meu_canal], pontos[melhor]
        r["tem_5"] = any(x["canal"] > 14 for x in redes if x["ssid"] and x["ssid"] == next((y["ssid"] for y in redes if y["bssid"] == meu_bssid), None))
        if melhor != meu_canal and agora_ - mel >= 40 and agora_ > mel * 1.3:
            r["dica"] = f"O canal {meu_canal} está disputado por {r['mesmo']} rede(s) vizinha(s). Trocar o canal do roteador para {melhor} deve melhorar."
            r["nivel"] = "aviso"
        elif meu_canal not in (1, 6, 11) and agora_ > mel:
            r["dica"] = f"O canal {meu_canal} se sobrepõe a canais vizinhos. Os canais 1, 6 e 11 são os mais limpos; o {melhor} é o menos disputado."
            r["nivel"] = "aviso"
        else:
            r["dica"] = "Seu canal está bem posicionado em relação às redes vizinhas."
            r["nivel"] = "ok"
        if r["tem_5"]:
            r["dica"] += " Sua rede também aparece em 5 GHz: se o aparelho ficar perto do roteador, prefira essa faixa (mais rápida)."
    else:
        mesmo = sum(1 for x in outras if x["canal"] == meu_canal)
        r.update(mesmo=mesmo, nivel="ok" if mesmo <= 2 else "aviso",
                 dica="Você está em 5 GHz, a faixa mais rápida e menos congestionada." +
                      ("" if mesmo <= 2 else f" Há {mesmo} redes no mesmo canal; mude o canal do roteador."))
    return r


def classe_seguranca(auth):
    a = str(auth or "").lower()
    if re.search(r"abert|open|nenhum|none", a) or not a:
        return "aberta"
    if "wep" in a or (re.search(r"wpa(?!2|3)", a) and "enterprise" not in a and "empres" not in a):
        return "fraca"
    if "enterprise" in a or "empres" in a:
        return "empresa"
    return "ok"


def sem_wifi(texto):
    """True se a saída do netsh mostra que o computador não tem Wi-Fi (serviço desligado ou sem placa)."""
    return bool(re.search(r"wlansvc|WLAN AutoConfig|not running|no wireless interface|n[ãa]o est[áa] em execu|nenhuma interface (?:sem fio|sem|wireless)|there is no wireless", str(texto), re.I))


def resumir_vizinhas(redes, meu_ssid, meu_bssid):
    """Agrupa os pontos de acesso por nome e segurança e marca o que merece cuidado. Só lê o que o Windows já listou. Função pura."""
    grupos = {}
    for r in redes:
        nome = r.get("ssid") or ""
        cl = classe_seguranca(r.get("auth"))
        g = grupos.setdefault((nome, cl), {"nome": nome or "(rede oculta)", "oculta": not nome, "seg": cl, "auth": str(r.get("auth") or "")[:30], "sinal": 0,
                                           "canais": set(), "pontos": 0, "minha": False})
        g["sinal"] = max(g["sinal"], r.get("sinal") or 0)
        g["canais"].add(r["canal"])
        g["pontos"] += 1
        if meu_bssid and r.get("bssid") == meu_bssid:
            g["minha"] = True
    lista = []
    for g in grupos.values():
        g["canais"] = sorted(g["canais"])
        g["banda"] = "/".join(b for b, ok_ in (("2,4 GHz", any(c <= 14 for c in g["canais"])), ("5 GHz", any(c > 14 for c in g["canais"]))) if ok_)
        g["gemea"] = bool(meu_ssid and g["nome"] == meu_ssid and not g["minha"] and g["seg"] in ("aberta", "fraca"))
        lista.append(g)
    lista.sort(key=lambda g: (not g["minha"], -g["sinal"], g["nome"]))
    return {"lista": lista[:40], "total": len(lista), "abertas": sum(1 for g in lista if g["seg"] == "aberta" and not g["minha"]),
            "fracas": sum(1 for g in lista if g["seg"] == "fraca" and not g["minha"]), "gemea": any(g["gemea"] for g in lista),
            "erro": "", "quando": agora()}


def escanear_canais():
    if not WIN:
        ferr["wifi"] = {"erro": "A busca de redes Wi-Fi só funciona no Windows.", "lista": [], "quando": agora()}
        return
    meu = rodar(["netsh", "wlan", "show", "interfaces"], 6)
    auth, cif, canal, radio = ler_wifi_seg(meu)
    mb = re.search(r"^\s*BSSID\s*:\s*([0-9a-fA-F:-]{17})", meu, re.M)
    saida_wifi = rodar(["netsh", "wlan", "show", "networks", "mode=bssid"], 15)
    redes = ler_redes_wifi(saida_wifi)
    _mb = mb.group(1).lower().replace(":", "-") if mb else None
    if redes:
        ferr["wifi"] = resumir_vizinhas(redes, ler_wifi(meu)[0], _mb)
    else:
        ferr["wifi"] = {"erro": "Este computador não tem Wi-Fi (o serviço de Wi-Fi do Windows está desligado ou não há placa). Para ver as redes por perto, use um computador com Wi-Fi ou um adaptador Wi-Fi USB.", "lista": [], "quando": agora(), "sem_wifi": True} if sem_wifi(saida_wifi) else {"erro": "Não encontrei redes Wi-Fi. Confira se o computador tem Wi-Fi ligado e a Localização ativa (Configurações > Privacidade e segurança > Localização).", "lista": [], "quando": agora()}
    if not canal:
        otim["canais"] = {"erro": "Você não está conectado por Wi-Fi (ou o Windows não informou o canal)."}
    elif not redes:
        otim["canais"] = {"meu_canal": canal, "erro": "O Windows não deixou ler as redes vizinhas. Ative a Localização em Configurações > Privacidade e segurança > Localização."}
    else:
        otim["canais"] = analisar_canais(redes, canal, mb.group(1).lower().replace(":", "-") if mb else None)
    otim["wifi_det"] = {"auth": auth, "radio": radio, "canal": canal}
    nome, _ = ler_wifi(meu)
    novo = achar_gemea(redes, nome, mb.group(1).lower().replace(":", "-") if mb else None, auth)
    if novo and not otim.get("gemea"):
        log("seguranca", f"ATENÇÃO: há uma rede sem senha com o mesmo nome da sua ({novo}).")
        avisar(f"Atenção: existe uma rede sem senha com o mesmo nome da sua ({novo}). Não conecte nela.", "seguranca")
    otim["gemea"] = novo


@resiliente
def loop_canais():
    time.sleep(25)
    while True:
        em_fundo("canais", escanear_canais)
        time.sleep(300)


DNS_TESTE = [("Cloudflare", "1.1.1.1"), ("Google", "8.8.8.8"), ("Quad9", "9.9.9.9"), ("OpenDNS", "208.67.222.222"), ("AdGuard", "94.140.14.14")]
DOMINIOS = ["google.com", "youtube.com", "globo.com", "uol.com.br", "netflix.com", "whatsapp.com", "mercadolivre.com.br", "instagram.com"]


def consulta_dns(servidor, nome, t=2.0):
    """Tempo (ms) de uma consulta DNS direta ao servidor; None se falhar."""
    id_ = secrets.randbits(16)
    t0 = time.time()
    r = ler_resposta_dns(udp(servidor, 53, montar_dns(nome, 1, id_), t), id_)
    return max(1, round((time.time() - t0) * 1000)) if r and r[0] == 0 and r[1] else None


def mediana(v):
    v = sorted(v)
    return v[len(v) // 2] if v else None


def comparar_dns(medidas, atual):
    """medidas: {nome: (servidor, [ms ou None])}. Devolve a lista ordenada e uma recomendação."""
    linhas = []
    for nome, (srv, ms) in medidas.items():
        ok = [x for x in ms if x is not None]
        linhas.append({"nome": nome, "servidor": srv, "ms": mediana(ok), "falhas": len(ms) - len(ok), "atual": srv in atual})
    linhas.sort(key=lambda x: (x["ms"] is None, x["ms"] or 0))
    melhor = linhas[0] if linhas and linhas[0]["ms"] is not None else None
    meu = next((x for x in linhas if x["atual"] and x["ms"] is not None), None)
    rec = ""
    if melhor and meu and not melhor["atual"] and meu["ms"] - melhor["ms"] >= 10 and meu["ms"] > melhor["ms"] * 1.3:
        rec = f"O DNS {melhor['nome']} ({melhor['servidor']}) respondeu em {melhor['ms']} ms, contra {meu['ms']} ms do que você usa agora. Vale trocar."
    elif melhor and not meu:
        rec = f"O mais rápido foi o {melhor['nome']} ({melhor['servidor']}), com {melhor['ms']} ms."
    elif melhor:
        rec = "O DNS que você usa já está entre os mais rápidos."
    return linhas, rec


def testar_dns():
    atual = []
    if WIN:
        atual = [d for d in ps("(Get-DnsClientServerAddress -AddressFamily IPv4|%{$_.ServerAddresses}|select -Unique) -join ' '", 10).split() if IP_RE.match(d)]
    elif info["gateway"]:
        atual = [info["gateway"]]
    cand = {("Seu DNS atual" if i == 0 else f"Seu DNS atual ({i + 1})"): (s, None) for i, s in enumerate(atual[:2])}
    for n, s in DNS_TESTE:
        if s not in atual:
            cand[n] = (s, None)
    tarefas = [(n, s, d) for n, (s, _) in cand.items() for d in DOMINIOS]
    with ThreadPoolExecutor(max_workers=8) as ex:
        tempos = list(ex.map(lambda x: consulta_dns(x[1], x[2]), tarefas))
    medidas = {n: (s, [t_ for (n2, _, _), t_ in zip(tarefas, tempos) if n2 == n]) for n, (s, _) in cand.items()}
    linhas, rec = comparar_dns(medidas, set(atual))
    melhor = next((x for x in linhas if x["ms"] is not None), None)
    sug = {"nome": melhor["nome"], "servidor": melhor["servidor"], "ms": melhor["ms"]} if melhor and not melhor["atual"] and melhor["servidor"] in DNS_PARES else None
    otim["dns"] = {"quando": agora(), "linhas": linhas, "rec": rec, "melhor": sug}
    log("otimizacao", "Teste de DNS: " + (rec or "sem resultado."))


# ---- trocar o DNS do computador -------------------------------------------------
# Só servidores da lista abaixo (os mesmos do teste) podem ser aplicados; o Windows pede confirmação de administrador.
DNS_PARES = {"1.1.1.1": ["1.1.1.1", "1.0.0.1"], "8.8.8.8": ["8.8.8.8", "8.8.4.4"], "9.9.9.9": ["9.9.9.9", "149.112.112.112"],
             "208.67.222.222": ["208.67.222.222", "208.67.220.220"], "94.140.14.14": ["94.140.14.14", "94.140.15.15"]}
ARQ_DNS = os.path.join(BASE, "dns_antes.json")
dns_est = {"msg": "", "pendente": None, "dominio": None, "admin": None, "ultima": ""}


def ip_valido(x):
    try:
        return isinstance(x, str) and ipaddress.ip_address(x).version == 4
    except ValueError:
        return False


def adaptador_dns():
    """{i: índice da conexão principal, d: DNS atuais, est: DNS fixo?, dom: PC em domínio?, adm: já é administrador?}"""
    out = ps("$r=@{};try{$i=[int](Get-NetRoute -DestinationPrefix '0.0.0.0/0'|sort RouteMetric|select -First 1).InterfaceIndex;$r.i=$i;"
             "$r.d=@((Get-DnsClientServerAddress -InterfaceIndex $i -AddressFamily IPv4).ServerAddresses);"
             "$g=(Get-NetAdapter -InterfaceIndex $i).InterfaceGuid;"
             "$ns=(Get-ItemProperty ('HKLM:\\SYSTEM\\CurrentControlSet\\Services\\Tcpip\\Parameters\\Interfaces\\'+$g)).NameServer;$r.est=[bool]$ns}catch{};"
             "try{$r.dom=[bool](Get-CimInstance Win32_ComputerSystem).PartOfDomain}catch{};"
             "try{$r.adm=([Security.Principal.WindowsPrincipal][Security.Principal.WindowsIdentity]::GetCurrent()).IsInRole([Security.Principal.WindowsBuiltInRole]::Administrator)}catch{};"
             "$r|ConvertTo-Json -Compress", 20)
    try:
        j = json.loads(out[out.index("{"):out.rindex("}") + 1])
    except ValueError:
        return {}
    d = j.get("d")
    d = [d] if isinstance(d, str) else d or []
    r = {"i": j.get("i") if isinstance(j.get("i"), int) and j.get("i") > 0 else None, "d": [x for x in d if ip_valido(x)],
         "est": bool(j.get("est")), "dom": bool(j.get("dom")), "adm": bool(j.get("adm"))}
    dns_est["dominio"], dns_est["admin"] = r["dom"], r["adm"]
    return r


def definir_dns(indice, servidores, elevar):
    """Aplica servidores (lista) ou volta ao automático (None) na conexão. Devolve True/False. Só recebe valores já validados."""
    if not (isinstance(indice, int) and indice > 0) or (servidores and not all(ip_valido(x) for x in servidores)):
        return False
    cmd = ("Set-DnsClientServerAddress -InterfaceIndex %d -ServerAddresses ('%s')" % (indice, "','".join(servidores))) if servidores         else "Set-DnsClientServerAddress -InterfaceIndex %d -ResetServerAddresses" % indice
    cmd += ";Clear-DnsClientCache"
    if "OK" in ps("$ErrorActionPreference='Stop';try{" + cmd + ";'OK'}catch{'ERRO'}", 20):
        return True
    if not elevar:
        return False
    import base64
    b64 = base64.b64encode(("$ErrorActionPreference='Stop';" + cmd).encode("utf-16-le")).decode()
    out = ps("try{$p=Start-Process -FilePath powershell -ArgumentList '-NoProfile','-NonInteractive','-EncodedCommand','%s' -Verb RunAs -Wait -PassThru -WindowStyle Hidden;"
             "'RC='+$p.ExitCode}catch{'CANCELADO'}" % b64, 90)
    return "RC=0" in out


def trocar_dns(servidores, auto=False):
    """Troca o DNS por um par confiável, confere se funciona e desfaz sozinha se não funcionar."""
    a = adaptador_dns()
    if not a.get("i"):
        dns_est["msg"] = "Não consegui identificar a sua conexão."
        return False
    if not servidores or servidores not in DNS_PARES.values():
        dns_est["msg"] = "Servidor não permitido."
        return False
    if os.path.exists(ARQ_DNS) and set(a["d"]) <= {x for v in DNS_PARES.values() for x in v}:
        antes = ler_json(ARQ_DNS, {})  # já era um DNS nosso: mantém o original guardado
    else:
        antes = {"indice": a["i"], "servidores": a["d"] if a["est"] else [], "quando": agora()}
        salvar_json(ARQ_DNS, antes, True)
    if not definir_dns(a["i"], servidores, not auto):
        dns_est["msg"] = "Não foi trocado: " + ("o computador precisa estar como administrador." if auto else "você não confirmou, ou o Windows recusou.")
        return False
    time.sleep(1.5)
    if consulta_dns(servidores[0], "google.com", 3) is None:
        voltar_dns(silencioso=True)
        dns_est["msg"] = "O novo DNS não respondeu, então voltei ao anterior. Nada mudou."
        log("otimizacao", "DNS " + servidores[0] + " não respondeu; configuração anterior restaurada.")
        return False
    dns_est["msg"] = f"Pronto: agora você usa o DNS {servidores[0]}."
    dns_est["pendente"], dns_est["ultima"] = None, agora()
    log("otimizacao", f"DNS trocado para {servidores[0]}" + (" (automático)." if auto else "."))
    return True


def voltar_dns(silencioso=False):
    """Devolve o DNS ao que estava antes da Sentinela mexer (ou ao automático do roteador)."""
    a = adaptador_dns()
    antes = ler_json(ARQ_DNS, {})
    idx = a.get("i") or antes.get("indice")
    srv = [x for x in antes.get("servidores", []) if ip_valido(x)][:4] or None
    if not definir_dns(idx, srv, True):
        if not silencioso:
            dns_est["msg"] = "Não consegui voltar o DNS (confirmação não dada)."
        return False
    try:
        os.remove(ARQ_DNS)
    except OSError:
        pass
    if not silencioso:
        dns_est["msg"] = "DNS devolvido ao que era antes."
        log("otimizacao", "DNS devolvido à configuração anterior.")
    return True


def avaliar_dns_auto():
    """Se o teste achou um DNS bem mais rápido: aplica (se já for administrador) ou avisa para o usuário aplicar com um clique."""
    d = otim.get("dns") or {}
    m = d.get("melhor")
    if not m or "Vale trocar" not in (d.get("rec") or "") or m["servidor"] not in DNS_PARES:
        dns_est["pendente"] = None
        return
    a = adaptador_dns()
    if a.get("dom"):  # computador de empresa: o DNS interno é necessário
        return
    if conf("dns_auto") and a.get("adm") and varrer_liberado():
        if trocar_dns(DNS_PARES[m["servidor"]], auto=True):
            notificar("Sentinela", f"Troquei o DNS para {m['nome']}: {m['ms']} ms, bem mais rápido que o anterior.")
        return
    novo = dns_est["pendente"] is None or dns_est["pendente"]["servidor"] != m["servidor"]
    dns_est["pendente"] = {"nome": m["nome"], "servidor": m["servidor"], "ms": m["ms"]}
    if conf("dns_auto") and novo:
        notificar("Sentinela", f"Achei um DNS mais rápido ({m['nome']}). Abra Otimização para trocar com um clique.")


def loop_dns_auto():
    time.sleep(150)
    while True:
        if conf("dns_auto") and varrer_liberado():
            if em_fundo("dns", testar_dns):
                time.sleep(40)
            avaliar_dns_auto()
        time.sleep(6 * 3600)


def nota_carga(ms):
    """Nota do bufferbloat (quanto a latência sobe quando a internet está ocupada)."""
    return ("A", "Excelente") if ms < 30 else ("B", "Bom") if ms < 60 else ("C", "Regular") if ms < 150 else ("D", "Ruim")


def testar_carga():
    """Mede a latência parada e durante um download pesado; a diferença é o bufferbloat."""
    alvo = "1.1.1.1"
    parado = [x for x in (tcp(alvo) for _ in range(8)) if x]
    if len(parado) < 4:
        otim["carga"] = {"erro": "Não consegui medir a latência até a internet agora.", "quando": agora()}
        return
    cont, cl, fim = [0, ""], threading.Lock(), time.time() + 9
    ths = [threading.Thread(target=_baixar, args=(FONTES_DOWN[0], fim, cont, cl)) for _ in range(4)]
    for t in ths:
        t.start()
    time.sleep(1.5)
    carregado = []
    while time.time() < fim - 0.5:
        x = tcp(alvo)
        carregado.append(x if x else 2000)
        time.sleep(0.25)
    for t in ths:
        t.join()
    if cont[0] < 300_000 or len(carregado) < 4:
        otim["carga"] = {"erro": "O download de teste falhou, então não deu para medir sob carga.", "quando": agora()}
        return
    p, c = mediana(parado), mediana(carregado)
    nota, texto = nota_carga(c - p)
    otim["carga"] = {"quando": agora(), "parado": p, "carregado": c, "aumento": c - p, "nota": nota, "texto": texto,
                     "mbps": round(cont[0] * 8 / 7.5 / 1e6, 1)}
    log("otimizacao", f"Teste sob carga: latência {p} ms parada e {c} ms com a internet ocupada (nota {nota}).")


def veredito_roteador(gw_p, gw_c, gw_perda, net_p, net_c):
    """Interpreta as medidas: o roteador aguenta a carga ou está sofrendo? Função pura, sem rede."""
    sobe_gw = None if gw_p is None or gw_c is None else gw_c - gw_p
    sobe_net = None if net_p is None or net_c is None else net_c - net_p
    if gw_c is None and gw_perda >= 50:
        return "ruim", "Sofrendo muito", "Com a rede ocupada o roteador quase parou de responder. Reinicie-o e veja se há aparelhos baixando muito ao mesmo tempo."
    if gw_perda >= 5 or (sobe_gw is not None and sobe_gw >= 80):
        return "ruim", "Sofrendo", "Com a rede ocupada o roteador demora muito para responder ou perde pacotes. Ele está no limite: reinicie-o, deixe-o em local aberto e, se continuar, considere um modelo mais forte."
    if gw_perda >= 2 or (sobe_gw is not None and sobe_gw >= 30):
        return "aviso", "Sentindo o peso", "O roteador fica mais lento quando a rede está cheia, mas ainda responde. Se travar em horários de muito uso, vale trocar ou reposicionar."
    if sobe_net is not None and sobe_net >= 60:
        return "ok", "Aguenta bem", "O roteador não se abalou com a carga. A lentidão da internet com a rede cheia vem da fila da operadora (veja o teste 'Estabilidade com a internet ocupada' em Otimização)."
    return "ok", "Aguenta bem", "O roteador respondeu normalmente mesmo com a rede ocupada."


def testar_roteador_carga():
    """Mede a resposta do roteador parado e durante um download pesado. Não dá para ver dentro do roteador: a prova é como ele responde sob carga."""
    gw = info.get("gateway")
    if not gw:
        otim["rot_carga"] = {"erro": "Não achei o endereço do roteador nesta rede.", "quando": agora()}
        return
    alvo = "1.1.1.1"
    gp = [ping(gw, 1000) for _ in range(10)]
    gp_ok = [x for x in gp if x is not None]
    if len(gp_ok) < 5:
        otim["rot_carga"] = {"erro": "O roteador não respondeu direito nem parado. Veja a aba Diagnóstico.", "quando": agora()}
        return
    net_p = [x for x in (tcp(alvo) for _ in range(5)) if x]
    cont, cl, fim = [0, ""], threading.Lock(), time.time() + 10
    ths = [threading.Thread(target=_baixar, args=(FONTES_DOWN[0], fim, cont, cl)) for _ in range(6)]
    for t in ths:
        t.start()
    time.sleep(1.5)
    gc, nc = [], []
    while time.time() < fim - 0.5:
        gc.append(ping(gw, 1000))
        x = tcp(alvo)
        nc.append(x if x else 2000)
    for t in ths:
        t.join()
    if cont[0] < 300_000 or len(gc) < 4:
        otim["rot_carga"] = {"erro": "O download de teste falhou, então não deu para medir sob carga.", "quando": agora()}
        return
    gc_ok = [x for x in gc if x is not None]
    perda = round(100 * (len(gc) - len(gc_ok)) / len(gc))
    p, c = mediana(gp_ok), (mediana(gc_ok) if gc_ok else None)
    pior = max(gc_ok) if gc_ok else None
    npar, ncar = (mediana(net_p) if net_p else None), mediana(nc)
    nivel, titulo, texto = veredito_roteador(p, c, perda, npar, ncar)
    otim["rot_carga"] = {"quando": agora(), "gw": gw, "parado": p, "carregado": c, "pior": pior, "perda": perda, "net_parado": npar, "net_carregado": ncar,
                         "nivel": nivel, "titulo": titulo, "texto": texto, "mbps": round(cont[0] * 8 / 8.5 / 1e6, 1),
                         "wifi": bool(info["pc"].get("sinal"))}
    log("otimizacao", f"Roteador sob carga: {titulo} (resposta {p} ms parado e {c if c is not None else 'sem resposta'} ms ocupado, perda {perda}%).")


def ler_netstat_e(texto):
    m = re.search(r"^\s*Bytes\s+(\d+)\s+(\d+)", texto, re.M | re.I)
    return (int(m.group(1)), int(m.group(2))) if m else None


def bytes_rede():
    if WIN:
        return ler_netstat_e(rodar(["netstat", "-e"], 5))
    try:
        rx = tx = 0
        for ln in open("/proc/net/dev").read().splitlines()[2:]:
            nome, _, v = ln.partition(":")
            if nome.strip() != "lo":
                v = v.split()
                rx, tx = rx + int(v[0]), tx + int(v[8])
        return rx, tx
    except (OSError, ValueError, IndexError):
        return None


@resiliente
def loop_trafego():
    uso_dados.update({k: v for k, v in ler_json(ARQ_DADOS, {}).items() if isinstance(v, list) and len(v) == 2})
    ciclos = 0
    while True:
        b, t = bytes_rede(), time.time()
        if b and net_ant[0] and t > net_ant[0][1] and b[0] >= net_ant[0][0][0] and b[1] >= net_ant[0][0][1]:
            dt = t - net_ant[0][1]
            if b[0] - net_ant[0][0][0] < 10 ** 10 and b[1] - net_ant[0][0][1] < 10 ** 10:
                somar_dados(b[0] - net_ant[0][0][0], b[1] - net_ant[0][0][1])
            ciclos += 1
            if ciclos % 15 == 0:
                with dados_lock:
                    salvar_json(ARQ_DADOS, uso_dados)
            otim["trafego"] = {"baixa": round((b[0] - net_ant[0][0][0]) * 8 / dt / 1e6, 2),
                               "envia": round((b[1] - net_ant[0][0][1]) * 8 / dt / 1e6, 2)}
        net_ant[0] = (b, t) if b else None
        time.sleep(4)


def jitter(pontos):
    v = [x for x in pontos if x is not None]
    return round(sum(abs(a - b) for a, b in zip(v, v[1:])) / (len(v) - 1), 1) if len(v) > 2 else None


def qualidade_chamadas(media, jit, perda):
    """Nota simples para chamadas de vídeo e jogos online."""
    if media is None or perda is None:
        return None
    pts = 100 - max(0, media - 40) * 0.4 - (jit or 0) * 1.5 - perda * 6
    pts = max(0, min(100, round(pts)))
    return pts, ("Excelente" if pts >= 85 else "Boa" if pts >= 65 else "Regular" if pts >= 40 else "Ruim")


def recomendacoes(ctx):
    """Plano de otimização em ordem de importância. ctx: sinal, canais, dns, carga, vel, plano, jit, perda, aparelhos, quedas7."""
    r = []
    s = ctx.get("sinal")
    if s is not None and s < 40:
        r.append(("ruim", "Sinal do Wi-Fi fraco", f"O sinal neste computador está em {s}%. Chegue mais perto do roteador, tire-o de trás de móveis/paredes ou use um repetidor."))
    elif s is not None and s < 65:
        r.append(("aviso", "Sinal do Wi-Fi mediano", f"Sinal de {s}%. Deixar o roteador em local alto e central ajuda."))
    c = ctx.get("canais") or {}
    if c.get("nivel") == "aviso":
        r.append(("aviso", "Troque o canal do Wi-Fi", c.get("dica", "")))
    cg = ctx.get("carga") or {}
    if cg.get("nota") in ("C", "D"):
        r.append(("aviso", "A conexão trava quando está ocupada", f"A latência sobe {cg['aumento']} ms durante downloads (nota {cg['nota']}). No roteador, procure QoS, SQM ou Smart Queue e limite a velocidade a cerca de 90% da contratada."))
    d = ctx.get("dns") or {}
    if d.get("rec") and "Vale trocar" in d["rec"]:
        r.append(("aviso", "Troque o DNS", d["rec"]))
    v, plano = ctx.get("vel"), ctx.get("plano") or 0
    if v and plano and v < plano * 0.7:
        r.append(("aviso", "Velocidade abaixo do contratado", f"O melhor teste recente deu {v} Mbps, {round(100 * v / plano)}% dos {plano} Mbps do plano. Teste com cabo; se continuar baixo, fale com a operadora."))
    if (ctx.get("jit") or 0) > 25:
        r.append(("aviso", "A latência oscila muito", f"Variação média de {ctx['jit']} ms entre medições. Isso atrapalha chamadas de vídeo e jogos."))
    if (ctx.get("perda") or 0) >= 5:
        r.append(("ruim", "Há perda de pacotes", f"{ctx['perda']}% das medições ao roteador falharam. Verifique cabos, distância e interferência."))
    if ctx.get("quedas7", 0) >= 3:
        r.append(("aviso", "Quedas frequentes", f"{ctx['quedas7']} quedas nos últimos 7 dias. Guarde o Histórico para mostrar à operadora."))
    if ctx.get("online", 0) >= 25:
        r.append(("info", "Muitos aparelhos conectados", f"{ctx['online']} aparelhos online. Roteadores simples sofrem com tantos; considere um modelo melhor."))
    return [{"nivel": n, "titulo": t, "texto": x} for n, t, x in r]


# ---- atualização do programa --------------------------------------------------
# ---- atualização dentro do programa (assinada) ---------------------------------------
# Chave pública que confere as atualizações. A chave privada fica só com quem lança a versão.
CHAVE_PUBLICA = bytes.fromhex("0856bf86d2cc94881b7072413e9e1db7f97729f83886fd34df481cd196e88793")
URL_PADRAO = "https://raw.githubusercontent.com/barbosa01l/sentinela/main/versao.json"  # endereço https do versao.json; vazio = só o que o usuário configurar
ARQS_ATUALIZAVEIS = {"painel_rede.py": 4_000_000, "fabricantes.bin": 2_000_000}
ARQ_ATU = os.path.join(BASE, "atualizando.json")      # marca a atualização recém-instalada até ela provar que se mantém aberta
ARQ_ATU_BLOQ = os.path.join(BASE, "atu_bloqueada.json")  # versão que travou: não tenta de novo por 24 h
man_pend = {}

_P = 2 ** 255 - 19
_Q = 2 ** 252 + 27742317777372353535851937790883648493
_D = -121665 * pow(121666, _P - 2, _P) % _P
_I = pow(2, (_P - 1) // 4, _P)


def _x_de(y, sinal):
    if y >= _P:
        return None
    x2 = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    if x2 == 0:
        return None if sinal else 0
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P:
        x = x * _I % _P
    if (x * x - x2) % _P:
        return None
    return _P - x if (x & 1) != sinal else x


_GY = 4 * pow(5, _P - 2, _P) % _P
_GX = _x_de(_GY, 0)
_G = (_GX, _GY, 1, _GX * _GY % _P)


def _somar(A, B):
    a, b = (A[1] - A[0]) * (B[1] - B[0]) % _P, (A[1] + A[0]) * (B[1] + B[0]) % _P
    c, d = 2 * A[3] * B[3] * _D % _P, 2 * A[2] * B[2] % _P
    e, f, g, h = b - a, d - c, d + c, b + a
    return (e * f % _P, g * h % _P, f * g % _P, e * h % _P)


def _mult(s, A):
    R = (0, 1, 1, 0)
    while s:
        if s & 1:
            R = _somar(R, A)
        A = _somar(A, A)
        s >>= 1
    return R


def _ponto(b):
    if len(b) != 32:
        return None
    y = int.from_bytes(b, "little")
    x = _x_de(y & ((1 << 255) - 1), y >> 255)
    return None if x is None else (x, y & ((1 << 255) - 1), 1, x * (y & ((1 << 255) - 1)) % _P)


def ed25519_verificar(pub, msg, sig):
    """Confere uma assinatura Ed25519 (RFC 8032) só com a biblioteca padrão."""
    import hashlib
    if len(pub) != 32 or len(sig) != 64:
        return False
    A, R = _ponto(pub), _ponto(sig[:32])
    s = int.from_bytes(sig[32:], "little")
    if A is None or R is None or s >= _Q:
        return False
    h = int.from_bytes(hashlib.sha512(sig[:32] + pub + msg).digest(), "little") % _Q
    E, F = _mult(s, _G), _somar(R, _mult(h, A))
    return (E[0] * F[2] - F[0] * E[2]) % _P == 0 and (E[1] * F[2] - F[1] * E[2]) % _P == 0


def mensagem_assinada(versao, nome, sha):
    return f"sentinela|{versao}|{nome}|{sha}".encode()


def versao_tupla(v):
    try:
        return tuple(int(x) for x in str(v).split("."))
    except ValueError:
        return (0,)


def validar_manifesto(man, baixar, chave=None):
    """Baixa e confere cada arquivo do manifesto. Devolve (arquivos {nome: bytes}, erro). Só aceita o que tem assinatura válida."""
    import hashlib
    chave = chave or CHAVE_PUBLICA
    try:
        versao = str(man["versao"])
        itens = man["arquivos"]
        if not isinstance(itens, list) or not itens or len(itens) > 4:
            return None, "manifesto inválido"
    except (KeyError, TypeError):
        return None, "manifesto inválido"
    if versao_tupla(versao) <= versao_tupla(VERSAO):
        return None, "sem versão nova"
    saida = {}
    for it_ in itens:
        try:
            nome, url, sha, sig = str(it_["nome"]), str(it_["url"]), str(it_["sha256"]).lower(), bytes.fromhex(str(it_["assinatura"]))
        except (KeyError, TypeError, ValueError):
            return None, "arquivo mal descrito no manifesto"
        if nome not in ARQS_ATUALIZAVEIS or nome in saida or not url.startswith("https://"):
            return None, f"arquivo não permitido: {nome[:30]}"
        dados = baixar(url, ARQS_ATUALIZAVEIS[nome])
        if dados is None:
            return None, f"não consegui baixar {nome}"
        if hashlib.sha256(dados).hexdigest() != sha:
            return None, f"{nome}: o conteúdo não bate com o código informado"
        if not ed25519_verificar(chave, mensagem_assinada(versao, nome, sha), sig):
            return None, f"{nome}: ASSINATURA INVÁLIDA"
        saida[nome] = dados
    if "painel_rede.py" not in saida:
        return None, "o manifesto não traz o programa"
    try:
        src = saida["painel_rede.py"].decode("utf-8")
        compile(src, "painel_rede.py", "exec")
    except (UnicodeDecodeError, SyntaxError, ValueError):
        return None, "o programa novo tem erro de sintaxe"
    m = re.search(r'^VERSAO = "([\d.]+)"', src, re.M)
    if not m or m.group(1) != versao:
        return None, "a versão dentro do programa não confere com o manifesto"
    return saida, ""


def baixar_limitado(url, limite):
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=20) as f:
            dados = f.read(limite + 1)
        return dados if len(dados) <= limite else None
    except Exception:
        return None


def aplicar_arquivos(arquivos, pasta, versao):
    """Grava os arquivos já conferidos (com cópia de segurança), testa o programa novo e atualiza o código de integridade."""
    for nome, dados in arquivos.items():
        with open(os.path.join(pasta, nome + ".novo"), "wb") as f:
            f.write(dados)
    py = os.path.join(os.path.dirname(sys.executable), "python.exe")
    py = py if os.path.exists(py) else sys.executable
    teste = ("import importlib.machinery as m,importlib.util as u,sys;l=m.SourceFileLoader('t',sys.argv[1]);s=u.spec_from_loader('t',l);"
             "x=u.module_from_spec(s);l.exec_module(x);print('VERSAO='+x.VERSAO)")
    rc, out = rodar_rc([py, "-I", "-c", teste, os.path.join(pasta, "painel_rede.py.novo")], 30)
    if f"VERSAO={versao}" not in (out or ""):
        for nome in arquivos:
            try:
                os.remove(os.path.join(pasta, nome + ".novo"))
            except OSError:
                pass
        return False, "o programa novo não passou no teste de abertura"
    for nome in arquivos:
        atual = os.path.join(pasta, nome)
        if os.path.exists(atual):
            with open(atual, "rb") as a, open(atual + ".bak", "wb") as b:
                b.write(a.read())
        os.replace(atual + ".novo", atual)
    gravar_integridade(pasta)
    salvar_json(ARQ_ATU, {"para": versao, "de": VERSAO, "t": time.time(), "tentativas": 0, "arquivos": [n for n in arquivos if n in ARQS_ATUALIZAVEIS]})
    return True, ""


def gravar_integridade(pasta):
    import hashlib
    man = {}
    for nome in ARQS_ATUALIZAVEIS:
        try:
            with open(os.path.join(pasta, nome), "rb") as f:
                man[nome] = hashlib.sha256(f.read()).hexdigest()
        except OSError:
            pass
    salvar_json(os.path.join(pasta, "integridade.json"), man)


def conferir_atualizacao_recente(agora_t=None):
    """Depois de uma atualização, conta as aberturas. Se a versão nova não se mantém aberta (3 aberturas em 15 minutos sem se confirmar),
    volta para a cópia anterior e bloqueia essa versão por 24 h. Devolve True se voltou."""
    agora_t = agora_t or time.time()
    m = ler_json(ARQ_ATU, {})
    if not m:
        return False
    if m.get("para") != VERSAO or agora_t - float(m.get("t") or 0) > 900:
        try:
            os.remove(ARQ_ATU)
        except OSError:
            pass
        return False
    m["tentativas"] = int(m.get("tentativas") or 0) + 1
    if m["tentativas"] < 3:
        salvar_json(ARQ_ATU, m)
        return False
    pasta = os.path.dirname(os.path.abspath(__file__))
    n = 0
    for nome in m.get("arquivos") or []:
        bak = os.path.join(pasta, nome + ".bak")
        if nome in ARQS_ATUALIZAVEIS and os.path.exists(bak):
            try:
                os.replace(bak, os.path.join(pasta, nome))
                n += 1
            except OSError:
                pass
    gravar_integridade(pasta)
    salvar_json(ARQ_ATU_BLOQ, {"versao": VERSAO, "ate": agora_t + 86400})
    try:
        os.remove(ARQ_ATU)
    except OSError:
        pass
    if n:
        log("sistema", f"A versão {VERSAO} não se manteve aberta e a Sentinela voltou para a versão anterior. A {VERSAO} fica de lado por 24 horas.")
        avisar(f"A atualização {VERSAO} não funcionou neste computador e a Sentinela voltou sozinha para a versão anterior.", "seguranca")
    return n > 0


def confirmar_atualizacao():
    """Passados 90 s abertos, a versão nova está confirmada: apaga a marca de atualização recente."""
    time.sleep(90)
    m = ler_json(ARQ_ATU, {})
    if m.get("para") == VERSAO:
        try:
            os.remove(ARQ_ATU)
        except OSError:
            pass


def reiniciar():
    exe = sys.executable
    args = [exe, "-I", os.path.abspath(__file__), "--reiniciar"] + ([] if ultimo[1] else ["--oculto"])
    try:
        subprocess.Popen(args, creationflags=SEM_JANELA)
    except OSError as e:  # se não conseguiu abrir a nova, continua rodando a atual em vez de fechar tudo
        log("sistema", f"Não consegui reiniciar a Sentinela depois da atualização ({str(e)[:60]}). Feche e abra o programa para usar a nova versão.")
        atualiz["erro"] = "A nova versão foi instalada, mas não consegui reiniciar sozinha. Feche e abra a Sentinela."
        return
    threading.Timer(1.5, lambda: os._exit(0)).start()


def baixar_manifesto():
    url = cfg.get("url_versao") or URL_PADRAO
    if not url.startswith("https://"):
        return None
    dados = baixar_limitado(url, 65536)
    try:
        man = json.loads(dados) if dados else None
    except ValueError:
        man = None
    return man if isinstance(man, dict) else None


def texto_atualizacao(a, versao):
    """Frase em português com o resultado de uma verificação de atualização. Função pura."""
    if a.get("falha"):
        return a["falha"]
    if a.get("nova"):
        return f"Versão {a['nova']} encontrada" + (f", mas não foi instalada: {a['erro']}." if a.get("erro") else ". Instalando; a Sentinela reinicia sozinha e a janela abre de novo.")
    return f"Você já está com a versão mais nova ({versao})."


def checar_atualizacao(forcar=False):
    """Procura versão nova. Se houver e a atualização automática estiver ligada, confere a assinatura, instala e reinicia."""
    if not (cfg.get("url_versao") or URL_PADRAO).startswith("https://"):
        return
    atualiz["falha"] = ""
    man = baixar_manifesto()
    if not man or "versao" not in man:
        atualiz["falha"] = "Não consegui falar com o servidor de atualização. Confira a internet e tente de novo."
        log("sistema", "Não consegui verificar atualizações agora.")
        return
    atualiz["checado"] = agora()  # só conta como verificado quando o servidor respondeu de verdade
    nova = str(man["versao"])
    if versao_tupla(nova) <= versao_tupla(VERSAO):
        atualiz.update(nova=None, notas="")
        return
    bl = ler_json(ARQ_ATU_BLOQ, {})
    if isinstance(bl, dict) and bl.get("versao") == nova and time.time() < float(bl.get("ate") or 0):
        atualiz.update(nova=None, notas="")
        log("sistema", f"A versão {nova} travou neste computador e está de lado por 24 horas.")
        return
    atualiz.update(nova=nova, notas=str(man.get("notas", ""))[:200])
    man_pend.clear()
    man_pend.update(man)
    log("sistema", f"Versão {nova} disponível.")
    if conf("atualizar_auto") or forcar:
        instalar_atualizacao()


def instalar_atualizacao():
    if not man_pend:
        return
    arquivos, erro = validar_manifesto(dict(man_pend), baixar_limitado)
    if not arquivos:
        atualiz["erro"] = erro
        log("seguranca", f"Atualização recusada: {erro}.")
        if "ASSINATURA" in erro or "não bate" in erro:
            avisar(f"A Sentinela recusou uma atualização suspeita ({erro}).", "seguranca")
        return
    ok, erro = aplicar_arquivos(arquivos, os.path.dirname(os.path.abspath(__file__)), str(man_pend["versao"]))
    if not ok:
        atualiz["erro"] = erro
        log("sistema", f"Atualização não instalada: {erro}.")
        return
    atualiz["erro"] = ""
    log("sistema", f"Atualizada para a versão {man_pend['versao']}. Reiniciando.")
    notificar(NOME, f"Atualizada para a versão {man_pend['versao']}.")
    reiniciar()


# ---- ferramentas técnicas (aba Ferramentas): só leem informações -----------------------
ferr = {"trace": None, "conex": None, "rede": None, "nat": None, "porta": None, "cert": None, "wol": None, "wifi": None, "dns": None, "mtu": None}
ARQ_IPPUB = os.path.join(BASE, "ippub.json")
ippub = {"ip": "", "pais": "", "colo": "", "quando": "", "hist": [], "erro": ""}
HOST_OK = re.compile(r"^[A-Za-z0-9][A-Za-z0-9.-]{0,79}\Z")
RISCO_PORTAS = {21, 23, 1337, 3389, 4444, 5900, 6667, 31337}


def destino_valido(d):
    d = str(d or "").strip()
    return d if HOST_OK.match(d) and ".." not in d and not d.endswith("-") else ""


def _privado(ip):
    try:
        a = ipaddress.ip_address(ip)
    except ValueError:
        return False
    return a.is_private or a.is_loopback or a.is_link_local or (a.version == 4 and a in ipaddress.ip_network("100.64.0.0/10"))


def parse_tracert(txt):
    """Lê a saída do tracert (Windows) ou do traceroute (Linux) e devolve os saltos."""
    saltos = []
    for ln in str(txt).splitlines():
        m = re.match(r"^\s*(\d{1,2})\s+(.*)$", ln)
        if not m:
            continue
        resto = m.group(2)
        tempos = []
        for tk in re.finditer(r"(<\s*1|\d+(?:[.,]\d+)?)\s*ms|\*", resto):
            if tk.group(0) == "*":
                tempos.append(None)
            else:
                v = tk.group(1).replace(" ", "")
                tempos.append(0.5 if v == "<1" else float(v.replace(",", ".")))
        ips = re.findall(r"\b(\d{1,3}(?:\.\d{1,3}){3})\b", resto)
        if not tempos and not ips:
            continue
        ok = [t for t in tempos if t is not None]
        saltos.append({"n": int(m.group(1)), "ip": ips[-1] if ips else None, "ms": tempos[:3],
                       "media": round(sum(ok) / len(ok), 1) if ok else None})
    return saltos


def analisar_trace(saltos, gw):
    """Classifica cada salto e escreve, em português simples, onde está o atraso."""
    for sl in saltos:
        ip = sl["ip"]
        sl["tipo"] = "sem resposta" if not ip else "seu roteador" if gw and ip == gw else "rede local" if _privado(ip) else "internet"
    if not saltos:
        return "Não consegui traçar o caminho.", "atencao"
    resp = [sl for sl in saltos if sl["media"] is not None]
    if not resp:
        return "Nenhum salto respondeu. Pode ser bloqueio de ping no caminho ou a conexão estar fora do ar.", "ruim"
    primeiro = resp[0]
    if primeiro["tipo"] == "seu roteador" and primeiro["media"] >= 20:
        return f"O primeiro salto, o seu roteador, já demora {primeiro['media']} ms: o problema está entre este computador e o roteador (Wi-Fi, cabo ou o próprio roteador).", "ruim"
    maior, onde = 0, None
    for a, b in zip(resp, resp[1:]):
        if b["media"] - a["media"] > maior:
            maior, onde = b["media"] - a["media"], b
    fim = resp[-1]
    if onde is not None and maior >= 60:
        return (f"O atraso aumenta no salto {onde['n']} ({onde['tipo']}): sobe cerca de {int(maior)} ms ali. "
                f"Até lá o caminho está bom; depois disso o atraso vem do provedor ou da internet."), "atencao"
    sem = [sl for sl in saltos if sl["media"] is None]
    nota = " Saltos sem resposta no meio do caminho são normais: muitos roteadores não respondem a esse teste." if sem else ""
    return f"Caminho saudável: {len(saltos)} saltos, {fim['media']} ms até o último que respondeu.{nota}", "ok"


def rodar_trace(destino):
    d = destino_valido(destino)
    if not d:
        ferr["trace"] = {"erro": "Destino inválido. Use um nome (exemplo.com) ou um IP.", "saltos": [], "destino": str(destino)[:80], "quando": agora()}
        return
    if WIN:
        cmd = ["tracert", "-d", "-h", "20", "-w", "700", d]
    elif shutil.which("traceroute"):
        cmd = ["traceroute", "-n", "-m", "20", "-w", "1", "-q", "3", d]
    else:
        ferr["trace"] = {"erro": "O comando de traçar rota não existe neste computador.", "saltos": [], "destino": d, "quando": agora()}
        return
    saltos = parse_tracert(rodar(cmd, 100))
    texto, nivel = analisar_trace(saltos, info.get("gateway"))
    ferr["trace"] = {"destino": d, "quando": agora(), "saltos": saltos, "texto": texto, "nivel": nivel, "erro": ""}
    log("sistema", f"Rota até {d}: {len(saltos)} saltos.")


def achar_mtu(testa, baixo=500, alto=1472):
    """Busca binária do maior tamanho de dados que passa sem fragmentar. testa(tam) -> True/False/None. None se nem o menor passa. Função pura."""
    if testa(baixo) is not True:
        return None
    if testa(alto) is True:
        return alto
    lo, hi = baixo, alto
    while hi - lo > 1:
        meio = (lo + hi) // 2
        if testa(meio) is True:
            lo = meio
        else:
            hi = meio
    return lo


def texto_mtu(mtu):
    if mtu >= 1500:
        return "ok", "MTU normal (1500). Nada a ajustar."
    if mtu >= 1492:
        return "ok", f"MTU {mtu}: é o valor típico de conexões PPPoE (muitas operadoras de fibra e ADSL). Está normal."
    if mtu >= 1400:
        return "atencao", f"MTU {mtu}: menor que o comum. Pode haver VPN, túnel ou ajuste da operadora no caminho. Se algum site abre pela metade ou trava, é por aqui."
    return "ruim", f"MTU {mtu}: muito baixo. Isso deixa a internet lenta e faz sites e e-mails travarem. Peça à operadora ou confira o ajuste de MTU do roteador."


def testar_mtu():
    host = "1.1.1.1"

    def testa(tam):
        cmd = ["ping", "-n", "1", "-f", "-l", str(tam), "-w", "1500", host] if WIN else ["ping", "-c", "1", "-M", "do", "-s", str(tam), "-W", "2", host]
        out = rodar(cmd, 6)
        if re.search(r"fragment|frag needed|too long|message too long", out, re.I):
            return False
        return True if ler_ping(out) is not None else None
    dados = achar_mtu(testa)
    if dados is None:
        ferr["mtu"] = {"erro": "Sem resposta da internet para este teste. Confira a conexão e tente de novo.", "quando": agora()}
        return
    nivel, txt = texto_mtu(dados + 28)
    ferr["mtu"] = {"erro": "", "mtu": dados + 28, "nivel": nivel, "texto": txt, "host": host, "quando": agora()}
    log("sistema", f"MTU do caminho até a internet: {dados + 28}.")


def classificar_nat(saltos, gw):
    """Olha os primeiros saltos depois do roteador: 100.64.x.x = CGNAT da operadora; um IP privado = segundo roteador (NAT duplo); dois ou mais = rede interna da operadora."""
    privados, cgnat = [], []
    for sl in saltos:
        ip = sl.get("ip")
        if not ip or (gw and ip == gw):
            continue
        try:
            a = ipaddress.ip_address(ip)
        except ValueError:
            continue
        if a in ipaddress.ip_network("100.64.0.0/10"):
            cgnat.append(ip)
        elif a.is_private:
            privados.append(ip)
        else:
            break
    if cgnat:
        return {"nivel": "ruim", "tipo": "cgnat", "ips": cgnat[:3], "texto": "A sua operadora usa CGNAT: o seu IP é compartilhado com outros clientes. Abrir portas no roteador, acessar a câmera ou o computador de fora de casa não vai funcionar sem ajuda dela (peça um IP público)."}
    if len(privados) >= 2:
        return {"nivel": "atencao", "tipo": "operadora", "ips": privados[:3], "texto": f"Depois do seu roteador a conexão passa por {len(privados)} endereços privados antes de chegar à internet. Isso costuma ser a rede interna da operadora (comum em fibra), e não um aparelho seu. Se você tem outro modem ou roteador seu ligado antes da operadora, deixe-o em modo ponte (bridge). Se não tem, o que vale é isto: acessar o PC ou câmeras de fora de casa pode exigir pedir um IP público à operadora."}
    if privados:
        return {"nivel": "atencao", "tipo": "duplo", "ips": privados[:3], "texto": "Há um segundo roteador (ou modem com roteador) antes da internet: é o chamado NAT duplo. Pode atrapalhar jogos, câmeras e acesso remoto. Deixe o aparelho da operadora em modo ponte (bridge)."}
    return {"nivel": "ok", "tipo": "normal", "ips": [], "texto": "Nenhum sinal de CGNAT nem de roteador duplo. O seu roteador fala direto com a internet."}


def rodar_nat():
    if WIN:
        cmd = ["tracert", "-d", "-h", "6", "-w", "700", "1.1.1.1"]
    elif shutil.which("traceroute"):
        cmd = ["traceroute", "-n", "-m", "6", "-w", "1", "-q", "2", "1.1.1.1"]
    else:
        ferr["nat"] = {"erro": "O comando de traçar rota não existe neste computador.", "quando": agora()}
        return
    saltos = parse_tracert(rodar(cmd, 60))
    if not saltos:
        ferr["nat"] = {"erro": "Não consegui traçar a rota agora. Confira a conexão.", "quando": agora()}
        return
    r = classificar_nat(saltos, info.get("gateway"))
    r.update(erro="", quando=agora())
    ferr["nat"] = r
    log("sistema", f"Verificação de CGNAT: {r['tipo']}.")


def testar_porta(host, porta):
    h = destino_valido(host)
    try:
        p = int(porta)
    except (TypeError, ValueError):
        p = 0
    if not h or not 1 <= p <= 65535:
        ferr["porta"] = {"erro": "Endereço ou porta inválidos.", "quando": agora()}
        return
    t0 = time.time()
    try:
        c = socket.create_connection((h, p), timeout=4)
        c.close()
        est, txt = "aberta", "A porta está aberta: alguém atendeu."
    except ConnectionRefusedError:
        est, txt = "fechada", "A porta está fechada: o aparelho respondeu que ninguém atende ali."
    except socket.timeout:
        est, txt = "sem resposta", "Sem resposta em 4 segundos: um firewall pode estar bloqueando, ou o aparelho está desligado."
    except socket.gaierror:
        est, txt = "nome", "Não encontrei esse nome. Confira se está escrito certo."
    except OSError:
        est, txt = "sem resposta", "Não consegui conectar: o aparelho está fora do ar ou sem rota."
    ferr["porta"] = {"erro": "", "host": h, "porta": p, "estado": est, "texto": txt, "ms": round((time.time() - t0) * 1000), "quando": agora()}
    log("seguranca", f"Teste de porta {h}:{p} → {est}.")


def verificar_cert(host):
    import ssl
    h = destino_valido(host)
    if not h:
        ferr["cert"] = {"erro": "Endereço inválido. Use um nome como exemplo.com.", "quando": agora()}
        return
    ctx = ssl.create_default_context()
    try:
        with socket.create_connection((h, 443), timeout=6) as c, ctx.wrap_socket(c, server_hostname=h) as sc:
            cert = sc.getpeercert()
            ver = sc.version() or ""
    except ssl.SSLCertVerificationError as e:
        ferr["cert"] = {"erro": "", "host": h, "valido": False, "texto": "O certificado NÃO é confiável: " + str(getattr(e, "verify_message", e))[:120], "quando": agora()}
        return
    except (OSError, ssl.SSLError):
        ferr["cert"] = {"erro": "Não consegui abrir uma conexão segura (porta 443) com esse endereço.", "quando": agora()}
        return
    def nome(seq):
        return ", ".join(v for par in seq for k, v in par if k in ("commonName", "organizationName"))[:100]
    try:
        fim = datetime.strptime(cert["notAfter"], "%b %d %H:%M:%S %Y %Z")
        dias = (fim - datetime.utcnow()).days
    except (KeyError, ValueError):
        fim, dias = None, None
    if dias is None:
        txt = "Certificado confiável, mas não consegui ler a validade."
    elif dias < 0:
        txt = f"O certificado venceu há {-dias} dia(s)."
    elif dias <= 14:
        txt = f"Atenção: o certificado vence em {dias} dia(s)."
    else:
        txt = f"Certificado confiável e válido por mais {dias} dia(s)."
    ferr["cert"] = {"erro": "", "host": h, "valido": dias is not None and dias >= 0, "dias": dias, "texto": txt,
                    "emissor": nome(cert.get("issuer", ())), "para": nome(cert.get("subject", ())), "ate": fim.strftime("%Y-%m-%d") if fim else "", "tls": ver, "quando": agora()}
    log("sistema", f"Certificado de {h} verificado.")


def ler_cert_dias(host, porta=443):
    """Dias até o certificado do servidor vencer. Devolve {'dias': int|None, 'confiavel': bool, 'motivo': str}, ou None se não conectou."""
    import ssl
    h = destino_valido(host)
    if not h:
        return None
    try:
        with socket.create_connection((h, int(porta)), timeout=6) as c, ssl.create_default_context().wrap_socket(c, server_hostname=h) as sc:
            cert = sc.getpeercert()
    except ssl.SSLCertVerificationError as e:
        return {"dias": None, "confiavel": False, "motivo": str(getattr(e, "verify_message", e))[:100]}
    except (OSError, ssl.SSLError, ValueError):
        return None
    try:
        return {"dias": (datetime.strptime(cert["notAfter"], "%b %d %H:%M:%S %Y %Z") - datetime.utcnow()).days, "confiavel": True, "motivo": ""}
    except (KeyError, ValueError, TypeError):
        return {"dias": None, "confiavel": True, "motivo": ""}


def avaliar_cert_servico(nome, r, antes):
    """(estado, mensagem|None). Só devolve mensagem quando o estado muda para vencendo/vencido/inválido. Função pura."""
    if r is None:
        return antes, None
    if not r["confiavel"]:
        est, msg = "invalido", f"O certificado de {nome} não é confiável ({r['motivo']}). Os usuários vão ver aviso de site inseguro."
    elif r["dias"] is None:
        return antes, None
    elif r["dias"] < 0:
        est, msg = "vencido", f"O certificado de {nome} venceu há {-r['dias']} dia(s). Renove agora."
    elif r["dias"] <= 14:
        est, msg = "vencendo", f"O certificado de {nome} vence em {r['dias']} dia(s). Renove antes disso."
    else:
        return "ok", None
    return est, (msg if est != antes else None)


@resiliente
def loop_certificados():
    """Uma vez por dia confere o certificado dos serviços monitorados que usam a porta 443."""
    time.sleep(240)
    est = {}
    while True:
        for sv in list(conf("servicos")):
            if sv.get("porta") != 443:
                continue
            k = chave_serv(sv)
            est[k], msg = avaliar_cert_servico(sv["nome"], ler_cert_dias(sv["host"], 443), est.get(k))
            if msg:
                log("seguranca", msg)
                avisar(msg, "seguranca")
        time.sleep(24 * 3600)


def acordar(mac):
    """Manda o 'pacote mágico' do Wake-on-LAN. Só para aparelhos que a Sentinela já conhece."""
    if not (isinstance(mac, str) and MAC.match(mac) and mac != "este-pc" and mac in disp):
        ferr["wol"] = {"erro": "Aparelho desconhecido.", "quando": agora()}
        return
    b = bytes.fromhex(mac.replace("-", ""))
    pacote = b"\xff" * 6 + b * 16
    alvos = ["255.255.255.255"]
    try:
        if info.get("rede"):
            alvos.append(str(ipaddress.ip_network(info["rede"], strict=False).broadcast_address))
    except ValueError:
        pass
    enviados = 0
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sk:
        sk.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        for alvo in alvos:
            for porta in (9, 7):
                try:
                    sk.sendto(pacote, (alvo, porta))
                    enviados += 1
                except OSError:
                    pass
    nome_ = str(disp[mac].get("nome") or disp[mac].get("fab") or mac)[:40]
    ferr["wol"] = {"erro": "" if enviados else "Não consegui enviar o pacote.", "mac": mac, "nome": nome_, "quando": agora()}
    log("seguranca", f"Wake-on-LAN enviado para {nome_} ({mac}).")


def parse_conexoes(net, tarefas):
    """Junta o netstat -ano (conexões) com o tasklist (nome dos programas)."""
    nomes = {}
    for ln in str(tarefas).splitlines():
        m = re.match(r'^"([^"]+)","(\d+)"', ln.strip())
        if m:
            nomes[int(m.group(2))] = m.group(1)
    por = {}
    total = 0
    for ln in str(net).splitlines():
        p = ln.split()
        if len(p) < 5 or p[0].upper() != "TCP" or not p[3].upper().startswith("ESTAB") or not p[4].isdigit():
            continue
        dest, _, porta = p[2].rpartition(":")
        dest = dest.strip("[]")
        if not porta.isdigit() or dest.startswith("127.") or dest in ("::1", "0.0.0.0", "::"):
            continue
        total += 1
        pid = int(p[4])
        g = por.setdefault(pid, {"pid": pid, "programa": nomes.get(pid) or f"PID {pid}", "n": 0, "destinos": [], "portas": set(), "externo": False})
        g["n"] += 1
        if dest not in g["destinos"]:
            g["destinos"].append(dest)
        g["portas"].add(int(porta))
        g["externo"] = g["externo"] or not _privado(dest)
    lista = []
    for g in sorted(por.values(), key=lambda x: -x["n"])[:25]:
        g["risco"] = bool(g["portas"] & RISCO_PORTAS)
        g["portas"] = sorted(g["portas"])[:6]
        g["destinos"] = g["destinos"][:4]
        lista.append(g)
    return {"total": total, "programas": lista}


def coletar_conexoes():
    if not WIN:
        ferr["conex"] = {"erro": "A lista de conexões só funciona no Windows.", "programas": [], "total": 0, "quando": agora()}
        return
    r = parse_conexoes(rodar(["netstat", "-ano", "-p", "TCP"], 20), rodar(["tasklist", "/FO", "CSV", "/NH"], 25))
    r.update(quando=agora(), erro="")
    ferr["conex"] = r


def ler_cf_trace(txt):
    d = {}
    for ln in str(txt).splitlines():
        k, _, v = ln.partition("=")
        if _:
            d[k.strip()] = v.strip()
    try:
        ipaddress.ip_address(d.get("ip", ""))
    except ValueError:
        return None
    return {"ip": d["ip"], "pais": d.get("loc", "")[:2], "colo": d.get("colo", "")[:4]}


def atualizar_ippub():
    dados = baixar_limitado("https://www.cloudflare.com/cdn-cgi/trace", 4096)
    r = ler_cf_trace(dados.decode("utf-8", "ignore")) if dados else None
    if not r:
        ippub["erro"] = "Não consegui consultar o IP público agora."
        return False
    with lock:
        if ippub["ip"] and r["ip"] != ippub["ip"]:
            ippub["hist"] = (ippub["hist"] + [{"quando": agora(), "de": ippub["ip"], "para": r["ip"]}])[-30:]
            log("sistema", f"O IP público mudou de {ippub['ip']} para {r['ip']}.")
        ippub.update(r, quando=agora(), erro="")
        salvar_json(ARQ_IPPUB, {k: ippub[k] for k in ("ip", "pais", "colo", "quando", "hist")})
    return True


@resiliente
def loop_ippub():
    time.sleep(40)
    while True:
        atualizar_ippub()
        time.sleep(1800)


def mac_roteador_mudou(atual, novo):
    """True se, na mesma rede (mesmo IP de roteador e mesmo nome de Wi-Fi), o endereço físico do roteador trocou."""
    try:
        return bool(atual["gw"] and atual["gw"] == novo["gw"] and atual.get("gw_mac") and novo.get("gw_mac")
                    and atual["gw_mac"] != novo["gw_mac"] and (atual.get("ssid") or "") == (novo.get("ssid") or ""))
    except (KeyError, TypeError):
        return False


_mac_avisado = set()
ROTAS_FERR = {"/api/ferr-trace", "/api/ferr-conex", "/api/ferr-rede", "/api/ferr-ippub", "/api/ferr-nat", "/api/ferr-porta", "/api/ferr-cert", "/api/ferr-wol", "/api/ferr-wifi", "/api/ferr-dns", "/api/ferr-mtu"}


def papel_de(nome):
    """Papel atual (admin/leitura) de um usuário, lido das contas."""
    for u in ler_usuarios():
        if u["nome"].lower() == str(nome).lower():
            return u.get("papel")
    return None


def coletar_cfg_rede():
    if not WIN:
        ferr["rede"] = {"erro": "Só funciona no Windows.", "placas": [], "quando": agora()}
        return
    out = ps("$ErrorActionPreference='SilentlyContinue';$r=@(Get-NetIPConfiguration|Where-Object{$_.IPv4Address}|ForEach-Object{"
             "$a=Get-NetAdapter -InterfaceIndex $_.InterfaceIndex;@{nome=[string]$_.InterfaceAlias;desc=[string]$_.InterfaceDescription;"
             "ip=[string]$_.IPv4Address[0].IPAddress;prefixo=[int]$_.IPv4Address[0].PrefixLength;gw=[string]$_.IPv4DefaultGateway.NextHop;"
             "dns=@($_.DNSServer.ServerAddresses|Where-Object{$_ -notlike '*:*'});mac=[string]$a.MacAddress;vel=[string]$a.LinkSpeed;estado=[string]$a.Status}});"
             "ConvertTo-Json -InputObject $r -Depth 4 -Compress", 40)
    try:
        j = json.loads(out)
        placas = j if isinstance(j, list) else [j]
        placas = [p for p in placas if isinstance(p, dict)]
        for p in placas:
            d = p.get("dns")
            p["dns"] = d if isinstance(d, list) else ([d] if d else [])
    except (ValueError, TypeError):
        placas = None
    ferr["rede"] = {"placas": placas or [], "quando": agora(), "erro": "" if placas else "Não consegui ler a configuração de rede."}


_ult_checagem = [0.0]
SERVIDOR_ATIVO = [False]   # só o programa de verdade se atualiza sozinho; os testes não


def checar_ao_entrar():
    """Quando alguém entra no painel, confere se há versão nova (no máximo a cada 10 minutos)."""
    if not SERVIDOR_ATIVO[0] or time.time() - _ult_checagem[0] < 600 or not conf("atualizar_auto"):
        return
    _ult_checagem[0] = time.time()
    em_fundo("atualizacao", checar_atualizacao)


@resiliente
def loop_atualizacao():
    time.sleep(8)  # logo depois de abrir
    while True:
        _ult_checagem[0] = time.time()
        em_fundo("atualizacao", checar_atualizacao)
        time.sleep(3 * 3600)


# ---- relatório ------------------------------------------------------------------
def gerar_relatorio(e):
    import html as H_
    x = lambda t: H_.escape(str(t if t is not None else ""))
    p = [f"<!doctype html><meta charset=utf-8><title>Relatório da rede</title><style>body{{font:15px/1.5 Segoe UI,sans-serif;max-width:900px;margin:30px auto;padding:0 16px;color:#123}}"
         "table{border-collapse:collapse;width:100%;margin:8px 0 22px}td,th{border-bottom:1px solid #ccd;padding:6px 10px;text-align:left}h1,h2{margin:20px 0 6px}"
         ".ruim{color:#b22}.aviso{color:#a60}.ok{color:#176}</style>",
         f"<h1>Relatório da rede</h1><p>Gerado em {x(agora())} pela Sentinela {x(VERSAO)}. Computador: {x(e['info']['pc'].get('nome'))} · Roteador: {x(e['info']['gateway'])}</p>"]
    s = e["seguranca"]
    p.append(f"<h2>Segurança: nota {x(s['nota'])}/100</h2><table>")
    p += [f"<tr><td class={x(i['nivel'])}>{x(i['nivel']).upper()}</td><td><b>{x(i['titulo'])}</b><br>{x(i['detalhe'])}<br><i>{x(i['dica'])}</i></td></tr>" for i in s["itens"]]
    p.append("</table><h2>Aparelhos</h2><table><tr><th>Nome</th><th>Tipo</th><th>Fabricante</th><th>IP</th><th>Endereço físico</th><th>Portas abertas</th></tr>")
    for m, d in sorted(e["disp"].items(), key=lambda kv: kv[1].get("ip", "")):
        p.append(f"<tr><td>{x(d.get('nome') or d.get('host') or d.get('nb') or d.get('mdns'))}</td><td>{x(TIPOS_PT.get(d.get('tipo'), ''))}</td><td>{x(d.get('fab'))}</td>"
                 f"<td>{x(d.get('ip'))}</td><td>{x(m)}</td><td>{x(', '.join(str(q) for q in d.get('portas') or []))}</td></tr>")
    p.append("</table><h2>Recomendações</h2><ul>")
    p += [f"<li class={x(r['nivel'])}><b>{x(r['titulo'])}</b>: {x(r['texto'])}</li>" for r in e["otim"]["recomendacoes"]] or ["<li>Nada a corrigir agora.</li>"]
    p.append("</ul><h2>Velocidade (últimos testes)</h2><table><tr><th>Quando</th><th>Download</th><th>Upload</th></tr>")
    p += [f"<tr><td>{x(v['data'])}</td><td>{x(v['down'])} Mbps</td><td>{x(v['up'])} Mbps</td></tr>" for v in e["vel"]["lista"][:10]]
    p.append("</table><h2>Quedas</h2><table><tr><th>Início</th><th>Fim</th><th>Onde</th></tr>")
    p += [f"<tr><td>{x(q['inicio'])}</td><td>{x(q.get('fim') or 'em andamento')}</td><td>{x(q['tipo'])}</td></tr>" for q in e["quedas"][:30]]
    p.append("</table>")
    return "".join(p)


# ---- relatório para a operadora e comparação entre operadoras --------------------------------
FAIXAS = (("Madrugada (0h–6h)", 0, 6), ("Manhã (6h–12h)", 6, 12), ("Tarde (12h–18h)", 12, 18), ("Noite (18h–24h)", 18, 24))


def resumo_operadora(testes, plano, quedas_, desde, ini=None, agora_ts=None):
    """Agrupa os testes por operadora a partir da data 'desde' (texto). Função pura.
    Devolve {operadora: {testes, down_med, down_min, down_max, up_med, pct_plano, abaixo70, abaixo50, faixas:[(nome, mediana, n)], ping_med}}."""
    grupos = {}
    for t in testes:
        if t.get("down") is None or (t.get("data") or "") < desde:
            continue
        grupos.setdefault(t.get("operadora") or "(sem nome)", []).append(t)
    out = {}
    for nome, ts in grupos.items():
        d = [t["down"] for t in ts]
        u = [t["up"] for t in ts if t.get("up") is not None]
        pg = [t["ping"] for t in ts if t.get("ping") is not None]
        fx = []
        for rot, a, b in FAIXAS:
            v = [t["down"] for t in ts if a <= int((t.get("data") or "0000-00-00 00")[11:13] or 0) < b]
            fx.append((rot, mediana(v) if v else None, len(v)))
        out[nome] = {"testes": len(ts), "down_med": mediana(d), "down_min": min(d), "down_max": max(d), "up_med": mediana(u) if u else None,
                     "ping_med": mediana(pg) if pg else None,
                     "pct_plano": round(100 * mediana(d) / plano) if plano else None,
                     "abaixo70": round(100 * sum(1 for x in d if x < plano * 0.7) / len(d)) if plano else None,
                     "abaixo50": round(100 * sum(1 for x in d if x < plano * 0.5) / len(d)) if plano else None, "faixas": fx}
    return out


def quedas_internet(quedas_, desde):
    """Quedas em que o roteador respondia mas a internet não (as que dizem respeito à operadora)."""
    return [q for q in quedas_ if q.get("tipo") == "internet" and (q.get("inicio") or "") >= desde]


AJUSTES_DIAG = ("int_ping", "int_scan", "lat_alta", "vel_on", "vel_min", "plano", "operadora", "tema", "atualizar_auto", "lento_on", "lento_pct", "lento_n", "notif_win", "segundo_plano", "resumo_on", "resumo_hora")


def gerar_diagnostico(e):
    """Texto para a TI (ou para quem ajuda) entender o estado da Sentinela. Sem senhas, chaves, endereços físicos nem nomes de aparelhos."""
    import platform
    mascara = lambda t: re.sub(r"(?:[0-9a-fA-F]{2}[:-]){5}[0-9a-fA-F]{2}", "xx:xx:xx:xx:xx:xx", str(t))[:140]
    L = [f"Diagnóstico da Sentinela {VERSAO} - gerado em {agora()}",
         "Este arquivo não contém senhas, chaves, endereços físicos nem nomes dos seus aparelhos.", ""]
    L.append(f"Sistema: {platform.system()} {platform.release()} ({platform.version()[:40]}); Python {platform.python_version()}")
    pc = e["info"].get("pc") or {}
    L.append(f"Conexão deste computador: {pc.get('tipo') or '?'}" + (f", sinal {pc['sinal']}%" if pc.get("sinal") is not None else "") + f"; roteador {e['info'].get('gateway') or '?'}")
    L += ["", "== Medidas de agora =="]
    for a in e.get("alvos") or []:
        ms_ = lambda v: "-" if v is None else f"{v} ms"
        L.append(f"{a['nome']}: agora {'sem resposta' if a['atual'] is None else ms_(a['atual'])}, média {ms_(a.get('media'))}, pico {ms_(a.get('max'))}, perda {a.get('perda')}%")
    ds = list((e.get("disp") or {}).values())
    tipos = {}
    for d in ds:
        tipos[TIPOS_PT.get(d.get("tipo"), "Não identificado")] = tipos.get(TIPOS_PT.get(d.get("tipo"), "Não identificado"), 0) + 1
    L += ["", f"== Aparelhos: {len(ds)} conhecidos, {sum(1 for d in ds if d.get('online'))} online, {sum(1 for d in ds if d.get('novo'))} novos, {sum(1 for d in ds if d.get('conf'))} conferidos =="]
    L += [f"{n}: {q}" for n, q in sorted(tipos.items(), key=lambda kv: -kv[1])]
    oc = e.get("ocorr") or {}
    L += ["", "== Quedas e lentidões recentes (até 20) =="]
    for it in (oc.get("itens") or [])[:20]:
        L.append(f"{it['inicio']}  {it['kind']}  {it['dur']}  lado provável: {it['rotulo']}")
    if not oc.get("itens"):
        L.append("Nenhuma.")
    for k in ("r1", "r7", "r30"):
        if oc.get(k):
            L.append(f"{oc[k]['dias']} dia(s): {oc[k]['texto']}")
    L += ["", "== Velocidade (últimos 5 testes) =="]
    for v in ((e.get("vel") or {}).get("lista") or [])[:5]:
        L.append(f"{v.get('data')}  baixa {v.get('down')} Mbps  envia {v.get('up')} Mbps")
    L += ["", f"== Segurança: nota {e['seguranca'].get('nota')} =="]
    L += [f"[{i['nivel']}] {i['titulo']}" for i in e["seguranca"].get("itens") or []]
    L += ["", "== Ajustes =="] + [f"{k}: {e['ajustes'].get(k)}" for k in AJUSTES_DIAG if k in e.get("ajustes", {})]
    L += ["", "== Últimos registros do sistema (até 30) =="]
    n = 0
    for ev in e.get("eventos") or []:
        if ev.get("tipo") in ("sistema", "queda", "velocidade", "lentidao") and n < 30:
            L.append(f"{ev.get('quando')}  [{ev.get('tipo')}] {mascara(ev.get('texto'))}")
            n += 1
    return "\n".join(L) + "\n"


def gerar_relatorio_operadora(dias, testes, plano, operadora, quedas_, pc_info, disp_=None):
    import html as H_
    x = lambda t: H_.escape(str(t if t is not None else ""))
    desde = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(time.time() - dias * 86400))
    res = resumo_operadora(testes, plano, quedas_, desde)
    qi = quedas_internet(quedas_, desde)
    fora = 0
    for q in qi:
        a = ts_de(q["inicio"]); b = ts_de(q["fim"]) if q.get("fim") else time.time()
        if a and b and b > a:
            fora += b - a
    atual = res.get(operadora or "(sem nome)")
    p = [f"<!doctype html><meta charset=utf-8><title>Relatório para a operadora</title><style>body{{font:15px/1.55 Segoe UI,sans-serif;max-width:900px;margin:30px auto;padding:0 16px;color:#123}}"
         "table{border-collapse:collapse;width:100%;margin:8px 0 22px}td,th{border-bottom:1px solid #ccd;padding:6px 10px;text-align:left}h1,h2{margin:22px 0 6px}"
         ".ruim{color:#b22;font-weight:600}.ok{color:#176;font-weight:600}.mut{color:#567;font-size:13.5px}.caixa{background:#f2f7f6;border:1px solid #d3e2df;border-radius:8px;padding:12px 16px;margin:12px 0}"
         "@media print{body{margin:10px}}</style>",
         f"<h1>Relatório de qualidade da internet</h1><p>Operadora: <b>{x(operadora or 'não informada')}</b> · Plano contratado: <b>{x(plano) + ' Mbps' if plano else 'não informado'}</b><br>"
         f"Período: últimos {dias} dias (até {x(agora())}) · Computador: {x(pc_info.get('nome'))} · Conexão: {x(pc_info.get('tipo'))} · Gerado pela Sentinela {x(VERSAO)}</p>",
         "<p>Nome do titular: ________________________ &nbsp; Nº do protocolo: ________________</p>"]
    if atual:
        conc = []
        if plano:
            conc.append(f"A velocidade de download mediana foi <b>{x(atual['down_med'])} Mbps</b>, ou <b class={'ok' if atual['pct_plano'] >= 80 else 'ruim'}>{x(atual['pct_plano'])}%</b> do plano.")
            conc.append(f"Em <b>{x(atual['abaixo70'])}%</b> dos {x(atual['testes'])} testes a velocidade ficou abaixo de 70% do plano, e em <b>{x(atual['abaixo50'])}%</b> abaixo de 50%.")
        else:
            conc.append(f"A velocidade de download mediana foi {x(atual['down_med'])} Mbps em {x(atual['testes'])} testes.")
        conc.append(f"Quedas de internet (com o roteador funcionando): <b>{len(qi)}</b>, somando <b>{round(fora / 60)} minutos</b> fora do ar.")
        p.append("<div class=caixa><b>Resumo</b><ul>" + "".join(f"<li>{c}</li>" for c in conc) + "</ul></div>")
    else:
        p.append("<div class=caixa>Ainda não há testes de velocidade neste período para esta operadora. Faça testes na aba Velocidade e gere o relatório de novo.</div>")
    if res:
        p.append("<h2>Velocidade por operadora</h2><table><tr><th>Operadora</th><th>Testes</th><th>Download (mediana)</th><th>Mín. – Máx.</th><th>Upload (mediana)</th><th>Ping</th><th>% do plano</th></tr>")
        for nome, r in sorted(res.items()):
            p.append(f"<tr><td>{x(nome)}</td><td>{x(r['testes'])}</td><td>{x(r['down_med'])} Mbps</td><td>{x(r['down_min'])} – {x(r['down_max'])}</td><td>{x(r['up_med'])} Mbps</td><td>{x(r['ping_med'])} ms</td><td>{x(str(r['pct_plano']) + '%' if r['pct_plano'] is not None else '-')}</td></tr>")
        p.append("</table>")
    if atual:
        p.append("<h2>Velocidade por horário do dia</h2><table><tr><th>Faixa</th><th>Testes</th><th>Download (mediana)</th></tr>")
        for rot, med, n in atual["faixas"]:
            p.append(f"<tr><td>{x(rot)}</td><td>{x(n)}</td><td>{x(str(med) + ' Mbps' if med is not None else 'sem testes')}</td></tr>")
        p.append("</table>")
    p.append(f"<h2>Quedas de internet ({len(qi)})</h2><table><tr><th>Início</th><th>Fim</th></tr>")
    p += [f"<tr><td>{x(q['inicio'])}</td><td>{x(q.get('fim') or 'em andamento')}</td></tr>" for q in qi[-60:]] or ["<tr><td colspan=2>Nenhuma queda de internet registrada no período.</td></tr>"]
    p.append("</table><h2>Últimos testes</h2><table><tr><th>Quando</th><th>Operadora</th><th>Download</th><th>Upload</th><th>Ping</th><th>Placa de rede</th></tr>")
    ult = [t for t in testes if (t.get("data") or "") >= desde and t.get("down") is not None][-40:]
    p += [f"<tr><td>{x(t['data'])}</td><td>{x(t.get('operadora') or '(sem nome)')}</td><td>{x(t['down'])} Mbps</td><td>{x(t.get('up'))} Mbps</td><td>{x(t.get('ping'))} ms</td><td>{x(str(t.get('link_rx')) + ' Mbps' if t.get('link_rx') else '-')}</td></tr>" for t in ult]
    p.append("</table><h2>Como foi medido</h2><div class=mut><ul>"
             "<li>Os testes foram feitos neste computador, com várias conexões ao mesmo tempo, descartando os 2 primeiros segundos (partida lenta) e medindo o ritmo sustentado, contra servidores públicos de teste na internet.</li>"
             "<li>O resultado inclui o Wi-Fi ou cabo da casa e o roteador. Para ser mais convincente, faça alguns testes com o computador ligado por cabo diretamente ao roteador.</li>"
             "<li>As quedas só entram quando o roteador respondia e a internet não, ou seja, o problema estava do lado da operadora.</li>"
             "<li>Este relatório é uma evidência de apoio. Compare com as regras de qualidade da Anatel (anatel.gov.br) e guarde o número do protocolo de cada reclamação.</li></ul></div>")
    return "".join(p)


# ---- limpeza de caches ------------------------------------------------------------
limp = {"itens": []}
LIMPEZAS = {
    "dns": ("Cache de DNS", ["ipconfig", "/flushdns"],
            "Faz o computador esquecer os endereços de sites guardados. Resolve sites que não abrem, abrem errado ou ficaram lentos depois de uma troca de DNS."),
    "netbios": ("Cache de nomes do Windows", ["nbtstat", "-R"],
                "Esquece os nomes de computadores e impressoras da rede local. Ajuda quando um aparelho aparece com o nome antigo ou não é encontrado."),
    "arp": ("Cache de aparelhos da rede (ARP)", ["netsh", "interface", "ip", "delete", "arpcache"],
            "Esquece quais endereços físicos pertencem a quais IPs. Ajuda quando um aparelho trocou de IP e o computador continua falando com o endereço antigo."),
    "ip": ("Renovar o IP deste computador", ["ipconfig", "/renew"],
           "Pede um endereço novo ao roteador. A conexão pode cair por alguns segundos."),
}
PEDE_ADMIN = re.compile(r"eleva|elevat|administrador|administrator|negado|denied|privil|permiss", re.I)


def rodar_rc(cmd, t=25):
    """(código de saída, texto). Código None se o comando não existe ou demorou demais."""
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=t, creationflags=SEM_JANELA)
    except (subprocess.TimeoutExpired, OSError):
        return None, ""
    return r.returncode, decodificar(r.stdout + r.stderr)


def interpretar_limpeza(rc, texto):
    """(ok, precisa_admin, mensagem) a partir do resultado de um comando de limpeza."""
    if rc is None:
        return False, False, "Este comando só existe no Windows (ou demorou demais)."
    if PEDE_ADMIN.search(texto or ""):
        return False, True, "O Windows exige permissão de administrador para isso."
    if rc == 0:
        return True, False, "Feito."
    linha = next((x.strip() for x in (texto or "").splitlines() if x.strip()), "")
    return False, False, ("Não funcionou: " + linha[:100]) if linha else "Não funcionou."


def limpar_item(chave, admin=False):
    nome, cmd, _ = LIMPEZAS[chave]
    if admin and WIN:
        # só o comando fixo da lista é elevado, e o Windows mostra a janela de confirmação ao usuário
        args = ",".join("'%s'" % a for a in cmd[1:])
        out = ps("try{$p=Start-Process -FilePath '%s' -ArgumentList %s -Verb RunAs -Wait -PassThru -WindowStyle Hidden;"
                 "'RC='+$p.ExitCode}catch{'CANCELADO'}" % (cmd[0], args), 90)
        m = re.search(r"RC=(-?\d+)", out)
        if not m:
            ok, adm, msg = False, False, "Você não autorizou, ou o Windows não abriu a confirmação."
        else:
            ok, adm, msg = (True, False, "Feito (com permissão de administrador).") if m.group(1) == "0" else (False, False, "Não funcionou, mesmo como administrador.")
    else:
        rc, texto = rodar_rc(cmd)
        ok, adm, msg = interpretar_limpeza(rc, texto)
        if chave == "dns" and not ok and WIN:  # outro caminho, que dispensa administrador
            if "OK" in ps("$ErrorActionPreference='Stop';Clear-DnsClientCache;'OK'", 15):
                ok, adm, msg = True, False, "Feito."
    r = {"acao": chave, "nome": nome, "ok": ok, "admin": adm, "texto": msg, "quando": agora()}
    with lock:
        limp["itens"] = [x for x in limp["itens"] if x["acao"] != chave] + [r]
    log("otimizacao", f"Limpeza: {nome}: {msg}")
    return r


def limpar(chave, admin=False):
    for c in (["dns", "netbios", "arp"] if chave == "tudo" else [chave]):
        limpar_item(c, admin)


# ---- integridade do programa instalado -------------------------------------------
def checar_integridade():
    """Compara o programa e o banco de fabricantes com os códigos gravados pelo instalador."""
    import hashlib
    pasta = os.path.dirname(os.path.abspath(__file__))
    man = ler_json(os.path.join(pasta, "integridade.json"), {})
    if not man:
        return "sem-manifesto"
    try:
        for nome, esperado in man.items():
            with open(os.path.join(pasta, nome), "rb") as f:
                if hashlib.sha256(f.read()).hexdigest() != esperado:
                    return "alterado"
    except OSError:
        return "alterado"
    return "ok"


# ---- roteador: senha forte e lista de cuidados ------------------------------------------
SENHA_FACIL = "23456789ABCDEFGHJKLMNPQRSTUVWXYZ"   # sem 0, O, 1, I: não confunde ao digitar
SENHA_MAX = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!@#$*-_+=?"


def gerar_senha(tamanho=16, tipo="facil"):
    """Senha aleatória com o gerador seguro do sistema. Nada é guardado. Devolve (senha, bits de entropia)."""
    if tipo == "facil":
        n = min(48, max(12, int(tamanho)))
        c = [secrets.choice(SENHA_FACIL) for _ in range(n)]
        return "-".join("".join(c[i:i + 4]) for i in range(0, n, 4)), round(n * math.log2(len(SENHA_FACIL)))
    n = min(63, max(12, int(tamanho)))
    while True:
        c = [secrets.choice(SENHA_MAX) for _ in range(n)]
        if (any(x.islower() for x in c) and any(x.isupper() for x in c) and any(x.isdigit() for x in c)
                and any(x in "!@#$*-_+=?" for x in c)):
            return "".join(c), round(n * math.log2(len(SENHA_MAX)))


def forca_senha(bits):
    return "Muito forte" if bits >= 80 else "Forte" if bits >= 60 else "Média"


ROT_ITENS = {
    "senha_wifi": "Troquei a senha do Wi-Fi por uma forte (12 caracteres ou mais)",
    "senha_admin": "Troquei a senha do painel do roteador (e o usuário padrão, se o modelo deixar)",
    "wpa": "O Wi-Fi usa WPA2 com AES ou WPA3 (nunca WEP, TKIP ou aberto)",
    "wps": "Desliguei o WPS (conectar por botão ou PIN)",
    "remoto": "Desliguei o acesso ao painel do roteador pela internet",
    "upnp": "Desliguei o UPnP, se não preciso dele",
    "firmware": "Atualizei o firmware do roteador",
    "convidados": "Criei uma rede de convidados para visitas e aparelhos inteligentes",
}
DICAS_MARCA = [
    (("tp-link", "tplink", "mercusys", "archer"), "TP-Link: a senha do Wi-Fi costuma ficar em Sem fio (ou Wireless) > Configurações; a do painel, em Ferramentas do sistema (ou Administração) > Senha."),
    (("intelbras", "twibi", "action"), "Intelbras: procure em Rede > Wi-Fi para a senha do Wi-Fi e em Sistema ou Administração para a senha do painel. Alguns modelos também trocam pelo aplicativo Intelbras."),
    (("d-link", "dlink"), "D-Link: Wi-Fi em Configurações > Sem fio; senha do painel em Manutenção (ou Ferramentas) > Administrador."),
    (("huawei", "zte", "fiberhome", "sagemcom", "askey", "technicolor", "arcadyan"), "Este parece ser um roteador de operadora. A senha do Wi-Fi costuma ficar em Wi-Fi ou WLAN, e muitas operadoras permitem trocar pelo aplicativo delas."),
    (("tenda",), "Tenda: Wi-Fi em Configurações de Wi-Fi; a senha do painel em Administração (ou Sistema)."),
    (("netgear",), "Netgear: Wi-Fi em Básico > Sem fio; senha do painel em Avançado > Administração."),
    (("asus",), "Asus: Wi-Fi em Rede sem fio > Geral; senha do painel em Administração > Sistema."),
    (("mikrotik",), "MikroTik: Wi-Fi em Wireless > Security Profiles; senha do painel em System > Users."),
    (("ubiquiti", "unifi"), "Ubiquiti: troque pelo controlador UniFi (Settings > WiFi e Admins)."),
    (("linksys",), "Linksys: Wi-Fi em Wi-Fi Settings; senha do painel em Connectivity > Router password."),
]


def dica_marca(texto):
    t = (texto or "").lower()
    return next((d for chaves, d in DICAS_MARCA if any(c in t for c in chaves)), "")


def dias_desde(data):
    try:
        return (datetime.now() - datetime.strptime(data, "%Y-%m-%d")).days
    except (TypeError, ValueError):
        return None


def resumo_roteador():
    """Dados da aba Roteador. Chamado com o lock já preso."""
    r = redes_conh.get(perfil["id"], {})
    gw = next((d for d in disp.values() if d.get("ip") == info["gateway"] and not d.get("meu")), {})
    fab = gw.get("fab") or gw.get("upnp_fab") or ""
    return {"ip": info["gateway"], "fab": fab, "modelo": gw.get("modelo", ""), "web": gw.get("web", ""),
            "dica": dica_marca(" ".join([fab, gw.get("modelo", ""), gw.get("web", "")])), "itens": ROT_ITENS,
            "vigia": {"base": (r.get("rot_base") or {}).get("quando"), "alt": list(rot_vig["alt"]) if rot_vig["rede"] == perfil["id"] else [], "quando": rot_vig["quando"], "rodando": "rotvig" in otim["rodando"]},
            "marcados": list(r.get("lista", [])), "senha_trocada": r.get("senha_trocada"), "wifi": dict(otim["wifi_det"])}


def resumo_redes():
    return [{"id": i, "nome": r["nome"], "ssid": r.get("ssid", ""), "ultima": r.get("ultima", ""), "varrer": bool(r.get("varrer")),
             "atual": i == perfil["id"], "aparelhos": (len(disp) if i == perfil["id"] else None)}
            for i, r in sorted(redes_conh.items(), key=lambda kv: kv[1].get("ultima", ""), reverse=True)]


def resumo_otim():
    """Tudo da aba Otimização que depende de várias fontes. Chamado com o lock já preso."""
    alv = {n: list(h) for n, h in hist.items()}
    ref = alv.get("Roteador") or next(iter(alv.values()), [])
    ext = next((h for n, h in alv.items() if n.startswith("Google DNS")), [])
    v = [x for x in ref if x is not None]
    perda = round(100 * (len(ref) - len(v)) / len(ref)) if ref else None
    ve = [x for x in ext if x is not None]
    j_ext, j_rot = jitter(ext), jitter(ref)
    q = qualidade_chamadas(round(sum(ve) / len(ve)) if ve else None, j_ext, round(100 * (len(ext) - len(ve)) / len(ext)) if ext else None)
    lim = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(time.time() - 7 * 86400))
    melhor = round(max([r["down"] for r in list(vel)[-5:] if r.get("down") is not None] or [0]), 1) or None
    ctx = {"sinal": info["pc"].get("sinal"), "canais": otim["canais"], "dns": otim["dns"], "carga": otim["carga"],
           "vel": melhor, "plano": conf("plano"), "jit": j_ext, "perda": perda,
           "quedas7": sum(1 for x in quedas if x["inicio"] >= lim), "online": sum(1 for d in disp.values() if d.get("online"))}
    return {"canais": otim["canais"], "dns": otim["dns"], "carga": otim["carga"], "rot_carga": otim["rot_carga"], "rodando": list(otim["rodando"]),
            "dns_ctl": {"auto": bool(conf("dns_auto")), "msg": dns_est["msg"], "pendente": dns_est["pendente"], "dominio": dns_est["dominio"],
                        "admin": dns_est["admin"], "trocado": os.path.exists(ARQ_DNS), "ocupado": "dnsmudar" in otim["rodando"]},
            "trafego": otim["trafego"], "wifi": otim["wifi_det"], "jitter": j_ext, "jitter_rot": j_rot,
            "qualidade": {"pontos": q[0], "texto": q[1]} if q else None, "plano": conf("plano"), "melhor_down": melhor,
            "recomendacoes": recomendacoes(ctx) + [x for x in (manut.get("pc") or {}).get("achados", [])]}


# ---- manutenção: arquivos desnecessários, saúde do PC, programas de inicialização, consumo de dados ----------
manut = {"lixo": None, "pc": None, "inicio": None, "auto": None, "eventos": None}
ARQ_DADOS = os.path.join(BASE, "dados_uso.json")
uso_dados, dados_lock = {}, threading.Lock()


def e_reparse(st):
    """True para link simbólico ou junção: nunca se entra nem se apaga por eles."""
    return stat.S_ISLNK(st.st_mode) or bool(getattr(st, "st_file_attributes", 0) & 0x400)


def dentro(caminho, base):
    try:
        a, b = os.path.realpath(caminho), os.path.realpath(base)
        return os.path.commonpath([a, b]) == b and a != b
    except (ValueError, OSError):
        return False


def listar_arquivos(raiz, idade_s=0, rx=None, recursivo=True, agora_ts=None):
    """[(caminho, tamanho)] dos arquivos comuns de raiz mais velhos que idade_s. Não segue links nem junções. Só lê."""
    corte = (agora_ts or time.time()) - idade_s
    achados, pilha = [], [raiz]
    while pilha:
        d = pilha.pop()
        try:
            with os.scandir(d) as it:
                for e in it:
                    try:
                        st = e.stat(follow_symlinks=False)
                    except OSError:
                        continue
                    if e_reparse(st):
                        continue
                    if stat.S_ISDIR(st.st_mode):
                        if recursivo:
                            pilha.append(e.path)
                    elif stat.S_ISREG(st.st_mode) and st.st_mtime <= corte and (rx is None or rx.match(e.name)):
                        achados.append((e.path, st.st_size))
        except OSError:
            continue
    return achados


def categorias_lixo():
    """Lista fechada do que a Sentinela pode apagar. Cada raiz precisa estar dentro do perfil do usuário."""
    perfil = os.environ.get("USERPROFILE") or os.path.expanduser("~")
    local = os.environ.get("LOCALAPPDATA", "")
    temp = os.environ.get("TEMP", "")
    cats = []

    def ok(r):
        return bool(r) and os.path.isdir(r) and dentro(r, perfil)
    if ok(temp) and os.path.basename(os.path.normpath(temp)).lower() in ("temp", "tmp"):
        cats.append(("temp", "Arquivos temporários", "Sobras de programas na pasta Temp. Só os que não são mexidos há mais de 2 dias.", [(temp, 2 * 86400, None, True)]))
    wer = os.path.join(local, "Microsoft", "Windows", "WER")
    if local and ok(wer):
        cats.append(("wer", "Relatórios de erro do Windows", "Registros de travamentos antigos de programas.", [(wer, 2 * 86400, None, True)]))
    th = os.path.join(local, "Microsoft", "Windows", "Explorer")
    if local and ok(th):
        cats.append(("miniaturas", "Miniaturas de imagens", "O Windows recria sozinho quando precisar.", [(th, 0, re.compile(r"^thumbcache_.*\.db$", re.I), False)]))
    for id_, nome, rel in (("edge", "Cache do Microsoft Edge", ("Microsoft", "Edge", "User Data")), ("chrome", "Cache do Google Chrome", ("Google", "Chrome", "User Data"))):
        base = os.path.join(local, *rel) if local else ""
        raizes = []
        if base and os.path.isdir(base):
            for sub in sorted(os.listdir(base)):
                if sub == "Default" or re.fullmatch(r"Profile \d{1,3}", sub):
                    for pasta in ("Cache", "Code Cache", "GPUCache"):
                        r = os.path.join(base, sub, pasta)
                        if ok(r):
                            raizes.append((r, 0, None, True))
        if raizes:
            cats.append((id_, nome, "Só imagens e arquivos guardados para abrir sites mais rápido. Senhas, cookies e histórico não são tocados.", raizes))
    if os.path.isfile(ARQ_PING + ".antigo"):
        cats.append(("sentinela", "Registro antigo da Sentinela", "Cópia antiga das medições de ping, já substituída por uma nova.", [(BASE, 0, re.compile(r"^ping_log\.csv\.antigo$"), False)]))
    return cats


def livre_disco():
    try:
        u = shutil.disk_usage(os.environ.get("SystemDrive", "C:") + os.sep)
        return {"total": u.total, "livre": u.free}
    except OSError:
        return None


def lixeira_info():
    out = ps("try{$i=(New-Object -ComObject Shell.Application).NameSpace(0xA).Items();$t=0;foreach($x in $i){$t+=[int64]$x.Size};'N='+@($i).Count+';B='+$t}catch{'N=0;B=0'}", 20)
    m = re.search(r"N=(\d+);B=(\d+)", out)
    return (int(m.group(2)), int(m.group(1))) if m else (0, 0)


def analisar_lixo():
    itens = []
    for id_, nome, desc, raizes in categorias_lixo():
        tot, n = 0, 0
        for r, idade, rx, rec in raizes:
            for _, tam in listar_arquivos(r, idade, rx, rec):
                tot += tam
                n += 1
        itens.append({"id": id_, "nome": nome, "desc": desc, "bytes": tot, "arquivos": n, "irreversivel": False})
    if WIN:
        b, n = lixeira_info()
        itens.append({"id": "lixeira", "nome": "Lixeira", "desc": "Arquivos que você já apagou. Depois de esvaziar, não dá para recuperar.", "bytes": b, "arquivos": n, "irreversivel": True})
    manut["lixo"] = {"quando": agora(), "itens": itens, "disco": livre_disco()}


def limpar_categoria(id_):
    """Apaga só arquivos comuns dentro da raiz (conferindo de novo o caminho real). Devolve (bytes, arquivos, ignorados)."""
    cat = next((c for c in categorias_lixo() if c[0] == id_), None)
    if not cat:
        return 0, 0, 0
    liberado = n = ign = 0
    for r, idade, rx, rec in cat[3]:
        for caminho, tam in listar_arquivos(r, idade, rx, rec):
            try:
                if not dentro(caminho, r) or e_reparse(os.lstat(caminho)):
                    continue
                os.remove(caminho)
                liberado += tam
                n += 1
            except OSError:
                ign += 1  # em uso por algum programa
        if rec:
            for d, _, _ in os.walk(r, topdown=False, followlinks=False):
                if d != r and not e_reparse(os.lstat(d)):
                    try:
                        os.rmdir(d)  # só funciona se estiver vazia
                    except OSError:
                        pass
    return liberado, n, ign


def limpar_lixo(ids):
    res = []
    for i in ids:
        if i == "lixeira":
            if WIN:
                antes, _ = lixeira_info()
                ok_ = "OK" in ps("try{Clear-RecycleBin -Force -ErrorAction Stop;'OK'}catch{'ERRO'}", 60)
                res.append({"id": i, "bytes": antes if ok_ else 0, "arquivos": 0, "ignorados": 0 if ok_ else 1})
            continue
        b, n, ign = limpar_categoria(i)
        res.append({"id": i, "bytes": b, "arquivos": n, "ignorados": ign})
    tot = sum(r["bytes"] for r in res)
    log("otimizacao", f"Limpeza de arquivos: {tot // 1048576} MB liberados.")
    analisar_lixo()
    manut["lixo"]["resultado"] = {"quando": agora(), "bytes": tot, "ignorados": sum(r["ignorados"] for r in res)}


def avaliar_pc(d):
    """Achados sobre o computador a partir de {ram_total, ram_livre, boot, discos:[{letra,total,livre}], cpu}. Função pura."""
    it = []
    rt, rl = d.get("ram_total") or 0, d.get("ram_livre") or 0
    if rt:
        uso = round(100 * (rt - rl) / rt)
        if uso >= 90:
            it.append(("ruim", "Memória quase cheia", f"{uso}% da memória em uso. Feche programas e abas que não está usando; se for sempre assim, mais memória resolve."))
        elif uso >= 80:
            it.append(("aviso", "Memória alta", f"{uso}% da memória em uso."))
    for dk in d.get("discos") or []:
        if dk.get("total"):
            pct = round(100 * dk["livre"] / dk["total"])
            if pct < 8:
                it.append(("ruim", f"Disco {dk['letra']} quase cheio", f"Só {pct}% livre. Use a aba Limpeza e apague o que não precisa."))
            elif pct < 15:
                it.append(("aviso", f"Pouco espaço no disco {dk['letra']}", f"{pct}% livre. O Windows fica lento com o disco muito cheio."))
    dias = d.get("dias_ligado")
    if dias is not None and dias >= 7:
        it.append(("aviso", "O computador está ligado há muito tempo", f"Ligado há {dias} dias sem reiniciar. Reiniciar libera memória e aplica atualizações."))
    if (d.get("cpu") or 0) >= 90:
        it.append(("aviso", "Processador no limite", f"Uso de {d['cpu']}% agora. Veja os programas que mais usam memória abaixo."))
    return it


def ler_saude_pc():
    out = ps("$ErrorActionPreference='SilentlyContinue';$o=Get-CimInstance Win32_OperatingSystem;$r=@{ram_total=[int64]$o.TotalVisibleMemorySize*1024;ram_livre=[int64]$o.FreePhysicalMemory*1024;"
             "boot=$o.LastBootUpTime.ToString('s');cpu=[Nullable[int]](Get-CimInstance Win32_PerfFormattedData_PerfOS_Processor|?{$_.Name -eq '_Total'}|select -First 1).PercentProcessorTime;"
             "discos=@(Get-CimInstance Win32_LogicalDisk -Filter 'DriveType=3'|%{@{letra=$_.DeviceID;total=[int64]$_.Size;livre=[int64]$_.FreeSpace}});"
             "top=@(Get-Process|sort WorkingSet64 -Descending|select -First 6|%{@{n=$_.ProcessName;m=[int64]$_.WorkingSet64}})};$r|ConvertTo-Json -Compress -Depth 4", 30)
    try:
        j = json.loads(out[out.index("{"):out.rindex("}") + 1])
    except ValueError:
        manut["pc"] = {"quando": agora(), "erro": "Não consegui ler os dados do computador."}
        return
    dias = None
    b = ts_de((j.get("boot") or "").replace("T", " "))
    if b:
        dias = int((time.time() - b) // 86400)
    for k in ("discos", "top"):
        v = j.get(k)
        j[k] = [v] if isinstance(v, dict) else [x for x in (v or []) if isinstance(x, dict)]
    j["dias_ligado"] = dias
    j["top"] = [{"nome": NOMES_APPS.get(re.sub(r"[^\w .+-]", "", str(x.get("n")))[:40].lower(), re.sub(r"[^\w .+-]", "", str(x.get("n")))[:40]), "mb": round((x.get("m") or 0) / 1048576)} for x in j["top"]]
    j["discos"] = [{"letra": re.sub(r"[^A-Za-z:]", "", str(x.get("letra")))[:3], "total": x.get("total") or 0, "livre": x.get("livre") or 0} for x in j["discos"]]
    manut["pc"] = {"quando": agora(), "ram_total": j.get("ram_total"), "ram_livre": j.get("ram_livre"), "cpu": j.get("cpu"), "dias_ligado": dias,
                   "discos": j["discos"], "top": j["top"], "achados": [{"nivel": n, "titulo": t, "texto": x} for n, t, x in avaliar_pc(j)]}


# ---- vigia de mudanças no Windows: formas de um invasor se manter dentro do computador ----
ARQ_PERSIST = os.path.join(BASE, "persistencia.json")
persist = {"quando": None, "erro": "", "mudancas": [], "contagem": {}, "base_em": None}
_persist_lock = threading.Lock()
CAMINHO_RISCO = re.compile(r"\\appdata\\|\\temp\\|\\users\\public\\|\\programdata\\|\\downloads\\|\$recycle\.bin|\\windows\\temp\\", re.I)
CONFIAVEL = re.compile(r"\\programdata\\microsoft\\(windows defender|windows defender advanced threat protection)\\|\\appdata\\local\\microsoft\\(onedrive|windowsapps)\\", re.I)
COMANDO_RISCO = re.compile(r"-enc(odedcommand)?\s|frombase64string|mshta|wscript|cscript|regsvr32.*(http|/i:)|certutil.*-urlcache|bitsadmin.*/transfer|powershell.*(-w(indowstyle)?\s+hidden|downloadstring|iex)", re.I)


def _sem_versao(c):
    """Troca números de versão nas pastas (Defender, OneDrive...) para uma atualização normal não parecer mudança. Função pura."""
    return re.sub(r"\d+(\.\d+){1,}(-\d+)?", "#", str(c or ""))


def risco_comando(cmd):
    """'alto' se o comando usa técnicas típicas de invasor; 'medio' se roda de pasta gravável pelo usuário; senão ''. Função pura."""
    c = str(cmd or "")
    if COMANDO_RISCO.search(c):
        return "alto"
    m = re.match(r'\s*"([^"]+)"|\s*(\S+)', c)
    exe = (m.group(1) or m.group(2)) if m else ""  # só o programa que roda, não os argumentos
    if CONFIAVEL.search(exe):
        return ""
    return "medio" if CAMINHO_RISCO.search(exe) else ""


def _limpa(t, n=200):
    return re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", " ", str(t or "")).strip()[:n]


def normalizar_foto(j):
    """Aceita o JSON do PowerShell e devolve {categoria: {nome: comando}} só com texto limpo. Função pura."""
    out = {}
    if not isinstance(j, dict):
        return out
    for cat in ("inicio", "servicos", "tarefas", "usuarios", "admins", "hosts", "proxy", "certs", "portas"):
        v = j.get(cat)
        itens = [v] if isinstance(v, (dict, str)) else (v if isinstance(v, list) else [])
        d = {}
        for it in itens[:600]:
            if isinstance(it, dict):
                n, c = _limpa(it.get("n"), 120), _limpa(it.get("c"), 240)
            elif isinstance(it, str):
                n, c = _limpa(it, 120), ""
            else:
                continue
            if n:
                d[n] = c
        out[cat] = d
    return out


def comparar_persistencia(base, atual):
    """Compara duas fotos e lista o que apareceu ou mudou. Cada item: {tipo, nome, nivel, texto, cmd}. Função pura."""
    mud = []
    rotulo = {"inicio": "programa de inicialização", "servicos": "serviço do Windows", "tarefas": "tarefa agendada", "usuarios": "usuário local", "admins": "administrador",
              "hosts": "linha no arquivo hosts", "proxy": "proxy", "certs": "certificado raiz", "portas": "porta aberta"}
    for cat, nome_cat in rotulo.items():
        if cat not in base or cat not in atual:
            continue  # categoria que não foi lida em uma das fotos não gera falso alarme
        for n, c in atual[cat].items():
            antes = base[cat].get(n)
            novo, mudou = antes is None, antes is not None and _sem_versao(antes) != _sem_versao(c) and cat in ("inicio", "servicos", "tarefas", "proxy")
            if not (novo or mudou):
                continue
            r = risco_comando(c) if cat in ("inicio", "servicos", "tarefas") else ""
            if cat == "admins":
                nivel, tx = "ruim", f"{n} agora é administrador deste computador. Se você não fez isso, é sinal de invasão."
            elif cat == "usuarios":
                nivel, tx = "aviso", f"Foi criado o usuário local {n}. Se você não criou, desative-o."
            elif cat == "hosts":
                partes = n.split()
                if partes and partes[0] not in ("0.0.0.0", "127.0.0.1", "::1") and len(partes) > 1:
                    nivel, tx = "ruim", f"O arquivo hosts agora manda {partes[1][:60]} para o endereço {partes[0][:40]}. Isso pode levar você a uma página falsa. Se você não editou, é sinal de vírus."
                else:
                    nivel, tx = "aviso", f"Foi adicionada uma linha ao arquivo hosts: {n[:100]}. Bloqueadores de anúncio fazem isso; se não foi você, confira."
            elif cat == "proxy":
                nivel, tx = "ruim", f"O Windows agora usa um proxy ({c[:100]}). Tudo que você acessa passa por esse endereço. Se não foi você nem a TI, é sinal de vírus."
            elif cat == "certs":
                nivel, tx = "aviso", f"Novo certificado raiz confiável: {c[:100]}. Quem controla um certificado raiz consegue interceptar conexões seguras. Se foi um programa de segurança ou da empresa que você instalou, tudo bem."
            elif cat == "portas":
                porta = int(re.search(r"TCP (\d+)", n).group(1)) if re.search(r"TCP (\d+)", n) else 0
                r2 = risco_comando(c)
                nivel = "ruim" if porta in PORTAS_INVASOR else "aviso"
                tx = f"O programa {n.split(' ', 2)[-1]} passou a aceitar conexões da rede na porta {porta}." + (" Essa porta é típica de ferramentas de invasores." if nivel == "ruim" else (" Ele roda de uma pasta incomum." if r2 else " Se foi uma instalação sua, está tudo bem."))
            else:
                nivel = "ruim" if r == "alto" else "aviso"
                tx = (f"Novo {nome_cat}: {n}" if novo else f"O {nome_cat} {n} mudou o que executa") + (f" ({c[:120]})." if c else ".")
                if r == "alto":
                    tx += " Usa técnicas típicas de programa malicioso."
                elif r == "medio":
                    tx += " Roda de uma pasta que qualquer programa pode escrever, o que é incomum para software legítimo."
                    nivel = "aviso"
                else:
                    tx += " Se foi uma instalação ou atualização sua, está tudo bem."
            mud.append({"tipo": cat, "nome": n, "nivel": nivel, "texto": tx, "cmd": c[:120]})
    ordem = {"ruim": 0, "aviso": 1}
    mud.sort(key=lambda m: ordem.get(m["nivel"], 2))
    return mud


PS_PERSIST = ("$ErrorActionPreference='SilentlyContinue';$r=@{};"
              "$r.inicio=@(foreach($k in 'HKCU:\\Software\\Microsoft\\Windows\\CurrentVersion\\Run','HKLM:\\Software\\Microsoft\\Windows\\CurrentVersion\\Run','HKLM:\\Software\\WOW6432Node\\Microsoft\\Windows\\CurrentVersion\\Run'){$p=Get-ItemProperty $k;if($p){$p.PSObject.Properties|?{$_.Name -notin 'PSPath','PSParentPath','PSChildName','PSDrive','PSProvider'}|%{@{n=$_.Name;c=[string]$_.Value}}}});"
              "$r.servicos=@(Get-CimInstance Win32_Service|?{$_.PathName -and $_.PathName -notmatch '(?i)\\\\windows\\\\(system32|syswow64|servicing|microsoft\\.net)'}|%{@{n=$_.Name;c=$_.PathName}});"
              "$r.tarefas=@(Get-ScheduledTask|?{$_.TaskPath -notmatch '^\\\\Microsoft\\\\'}|%{$a=$_.Actions|select -First 1;@{n=($_.TaskPath+$_.TaskName);c=(($a.Execute+' '+$a.Arguments).Trim())}});"
              "$r.usuarios=@(Get-LocalUser|%{@{n=$_.Name;c=[string]$_.Enabled}});"
              "$r.admins=@(Get-LocalGroupMember -SID S-1-5-32-544|%{@{n=[string]$_.Name}});"
              "$r.hosts=@(Get-Content \"$env:windir\\System32\\drivers\\etc\\hosts\"|?{$_ -match '\\S' -and $_ -notmatch '^\\s*#'}|%{@{n=(($_ -replace '\\s+',' ').Trim())}});"
              "$s=Get-ItemProperty 'HKCU:\\Software\\Microsoft\\Windows\\CurrentVersion\\Internet Settings';$r.proxy=@();"
              "if($s.ProxyEnable -eq 1 -and $s.ProxyServer){$r.proxy+=@{n='Proxy do Windows';c=[string]$s.ProxyServer}};if($s.AutoConfigURL){$r.proxy+=@{n='Script de proxy (PAC)';c=[string]$s.AutoConfigURL}};"
              "$r.certs=@(foreach($st in 'LocalMachine','CurrentUser'){Get-ChildItem \"Cert:\\$st\\Root\"|%{@{n=($st.Substring(0,1)+':'+$_.Thumbprint);c=[string]$_.Subject}}});"
              "$m=@{};Get-Process|%{$m[[int]$_.Id]=$_};"
              "$r.portas=@(Get-NetTCPConnection -State Listen|?{$_.LocalAddress -notin '127.0.0.1','::1' -and $_.LocalPort -lt 49152}|%{$p=$m[[int]$_.OwningProcess];@{n=('TCP '+$_.LocalPort+' '+$p.ProcessName);c=[string]$p.Path}});"
              "$r|ConvertTo-Json -Compress -Depth 4")


def foto_persistencia():
    out = ps(PS_PERSIST, 60)
    try:
        j = json.loads(out[out.index("{"):out.rindex("}") + 1])
    except ValueError:
        return None
    return normalizar_foto(j)


def verificar_persistencia(foto=None):
    """Tira a foto, compara com a anterior e registra o que mudou. A primeira foto só cria a linha de base."""
    foto = foto if foto is not None else foto_persistencia()
    if not foto or not any(foto.values()):
        persist.update(quando=agora(), erro="Não consegui ler as informações do Windows." if WIN else "Só funciona no Windows.")
        return []
    novas = []
    with _persist_lock:
        arq = ler_json(ARQ_PERSIST, {})
        base = arq.get("base") if isinstance(arq.get("base"), dict) else None
        hist = [m for m in arq.get("mudancas", []) if isinstance(m, dict)][-50:]
        if base:
            novas = comparar_persistencia(base, foto)
            for m in novas:
                hist.append(dict(m, quando=agora()))
        else:
            log("seguranca", "Vigia de mudanças do Windows: criei a linha de base (o que existe hoje neste computador).")
        salvar_json(ARQ_PERSIST, {"base": foto, "mudancas": hist[-50:], "base_em": arq.get("base_em") or agora()})
        persist.update(quando=agora(), erro="", mudancas=hist[-10:][::-1], base_em=arq.get("base_em") or agora(),
                       contagem={k: len(v) for k, v in foto.items()})
    return novas


@resiliente
def loop_persistencia():
    time.sleep(150)
    while True:
        try:
            if WIN:
                for m in verificar_persistencia():
                    txt = "Mudança no Windows deste computador: " + m["texto"]
                    log("seguranca", txt)
                    if m["nivel"] == "ruim" or risco_comando(m["cmd"]) == "alto":
                        avisar(txt, "seguranca")
        except Exception as e:
            log("sistema", f"O vigia de mudanças do Windows falhou: {str(e)[:80]}")
        time.sleep(20 * 60)


# ---- isca na rede: portas que ninguém legítimo usa; quem bater nelas está explorando a rede ----
ARQ_ISCA = os.path.join(BASE, "isca.json")
# nenhuma destas está em PORTAS nem em PORTAS_VIGIA, para o scanner do Sentinela (neste e em outros PCs) nunca disparar a isca
PORTAS_ISCA = {1433: "banco de dados SQL Server", 3306: "banco de dados MySQL", 5432: "banco de dados PostgreSQL", 6379: "Redis",
               9200: "Elasticsearch", 11211: "Memcached", 27017: "banco de dados MongoDB", 2375: "Docker sem proteção"}
isca = {"ativa": False, "portas": [], "falhas": {}, "eventos": [], "total": 0, "desde": None}
_isca_vistos = {}   # ip -> {"t": último aviso, "portas": {porta: instante}}
isca_lock = threading.Lock()


def ips_do_pc():
    """Endereços deste computador (a própria varredura dele não pode disparar a isca)."""
    r = {"127.0.0.1", "::1"}
    if info.get("ip"):
        r.add(info["ip"])
    try:
        for x in socket.getaddrinfo(socket.gethostname(), None):
            r.add(x[4][0])
    except OSError:
        pass
    return r


def classificar_toque(ip, porta, agora, vistos, ignorar, meus, gateway=None):
    """Decide o que um toque na isca significa. Devolve None (ignorar) ou {nivel, texto, avisar}. Só mexe em 'vistos'."""
    try:
        a = ipaddress.ip_address(str(ip).split("%")[0])
    except ValueError:
        return None
    if a.is_loopback or str(a) in meus or str(a) in set(ignorar or []) or (gateway and str(a) == gateway) or a.is_unspecified:
        return None
    v = vistos.setdefault(str(a), {"t": 0, "portas": {}})
    v["portas"] = {p: t for p, t in v["portas"].items() if agora - t < 60}
    v["portas"][porta] = agora
    publico = a.is_global
    varredura = len(v["portas"]) >= 3
    if publico:
        nivel, tx = "ruim", f"Alguém da internet ({a}) bateu na porta {porta} ({PORTAS_ISCA.get(porta, '')}) deste computador. Isso significa que essa porta está chegando da internet: confira o roteador."
    elif varredura:
        nivel, tx = "ruim", f"O aparelho {a} está varrendo as portas deste computador ({len(v['portas'])} portas em menos de 1 minuto). Se não é você nem a TI usando um scanner, desconecte esse aparelho."
    else:
        nivel, tx = "aviso", f"O aparelho {a} tentou conectar na porta {porta} ({PORTAS_ISCA.get(porta, '')}), que nenhum aparelho seu usa. Se for você ou a TI testando a rede, é só ignorar esse aparelho."
    avisa = agora - v["t"] > 1800 or (nivel == "ruim" and v.get("nivel") != "ruim")
    if avisa:
        v["t"] = agora
    v["nivel"] = max([nivel, v.get("nivel") or "aviso"], key=lambda n: n == "ruim")
    if len(vistos) > 500:
        for k in sorted(vistos, key=lambda k: vistos[k]["t"])[:250]:
            vistos.pop(k, None)
    return {"nivel": nivel, "texto": tx, "avisar": avisa, "ip": str(a), "porta": porta}


def nome_do_ip(ip):
    for d in list(disp.values()):
        if isinstance(d, dict) and d.get("ip") == ip and d.get("nome"):
            return str(d["nome"])[:40]
    return ""


def registrar_toque(ip, porta, agora=None):
    agora = agora or time.time()
    with isca_lock:
        r = classificar_toque(ip, porta, agora, _isca_vistos, cfg.get("isca_ignorar") or [], ips_do_pc(), info.get("gateway"))
        if not r:
            return None
        isca["total"] += 1
        ev = {"quando": datetime.now().strftime("%Y-%m-%d %H:%M:%S"), "ip": r["ip"], "nome": nome_do_ip(r["ip"]), "porta": porta, "nivel": r["nivel"], "texto": r["texto"]}
        ult = isca["eventos"][0] if isca["eventos"] else None
        if ult and ult["ip"] == ev["ip"] and ult["porta"] == porta and ult["quando"][:16] == ev["quando"][:16]:
            return r  # mesma tentativa repetida no mesmo minuto: não enche a lista
        isca["eventos"].insert(0, ev)
        del isca["eventos"][100:]
        salvar_json(ARQ_ISCA, {"eventos": isca["eventos"], "total": isca["total"]})
    return r


def abrir_isca():
    """Abre as portas da isca que estiverem livres. Devolve {porta: socket}."""
    abertas = {}
    for porta in PORTAS_ISCA:
        try:
            sk = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            if not WIN:
                sk.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)  # no Windows isso permitiria roubar a porta
            sk.bind(("0.0.0.0", porta))
            sk.listen(8)
            sk.setblocking(False)
            abertas[porta] = sk
            isca["falhas"].pop(porta, None)
        except OSError:
            isca["falhas"][porta] = "em uso por outro programa deste computador"
            try:
                sk.close()
            except OSError:
                pass
    return abertas


def fechar_isca(abertas):
    for sk in abertas.values():
        try:
            sk.close()
        except OSError:
            pass
    abertas.clear()


bloqueio = {"msg": "", "ok": None}


def validar_ip_bloqueio(ip):
    """Só endereços IPv4 de outros aparelhos. Nunca este PC, o roteador ou o endereço de retorno. Devolve (ip, erro)."""
    try:
        a = ipaddress.ip_address(ip) if isinstance(ip, str) else None
    except ValueError:
        a = None
    if not a or a.version != 4:
        return None, "Endereço inválido."
    if a.is_loopback or a.is_unspecified or a.is_multicast or str(a) in ips_do_pc() or str(a) == info.get("gateway"):
        return None, "Não bloqueio este computador nem o roteador, para não derrubar a sua rede."
    return str(a), ""


def rodar_admin_ps(cmd, t=90):
    """Roda um comando PowerShell como administrador (o Windows pede confirmação). True/False, ou None se a pessoa recusou."""
    b64 = base64.b64encode(cmd.encode("utf-16-le")).decode()
    out = ps("try{$p=Start-Process -FilePath powershell -ArgumentList '-NoProfile','-NonInteractive','-EncodedCommand','%s' -Verb RunAs -Wait -PassThru -WindowStyle Hidden;"
             "'RC='+$p.ExitCode}catch{'CANCELADO'}" % b64, t)
    if "CANCELADO" in out or "RC=" not in out:
        return None
    return "RC=0" in out


def regra_existe(ip):
    out = ps("@(Get-NetFirewallRule -DisplayName 'Sentinela bloqueio %s' -ErrorAction SilentlyContinue).Count" % ip, 20).strip()
    return out.endswith("1")


def bloquear_ip(ip, bloquear=True):
    """Cria (ou remove) uma regra do Firewall do Windows que impede esse aparelho de falar com ESTE computador. Reversível."""
    ip, erro = validar_ip_bloqueio(ip)
    if erro:
        bloqueio.update(msg=erro, ok=False)
        return
    if not WIN:
        bloqueio.update(msg="O bloqueio só funciona no Windows.", ok=False)
        return
    nome = "Sentinela bloqueio " + ip
    if bloquear:
        cmd = f"try{{New-NetFirewallRule -DisplayName '{nome}' -Group 'Sentinela' -Direction Inbound -Action Block -RemoteAddress {ip} -Profile Any -ErrorAction Stop|Out-Null;exit 0}}catch{{exit 1}}"
    else:
        cmd = f"try{{Remove-NetFirewallRule -DisplayName '{nome}' -ErrorAction Stop;exit 0}}catch{{exit 1}}"
    bloqueio.update(msg="Confirme a janela do Windows…", ok=None)
    r = rodar_admin_ps(cmd)
    existe = regra_existe(ip)
    if r is None:
        if existe == bloquear:  # a pessoa confirmou tarde: o Windows aplicou depois do tempo de espera
            r = True
        else:
            bloqueio.update(msg="Você não autorizou o pedido do Windows. Nada foi alterado.", ok=False)
            return
    if not r or existe != bloquear:
        bloqueio.update(msg="O Windows não aceitou a mudança no firewall. Nada foi alterado.", ok=False)
        return
    lista = [x for x in (cfg.get("bloqueados") or []) if isinstance(x, str) and x != ip]
    if bloquear:
        lista.append(ip)
    cfg["bloqueados"] = lista[-50:]
    salvar_json(ARQ_CFG, cfg, True)
    log("seguranca", f"{ip} foi {'bloqueado' if bloquear else 'desbloqueado'} neste computador pelo firewall do Windows.")
    bloqueio.update(msg=f"{ip} foi {'bloqueado' if bloquear else 'desbloqueado'} neste computador.", ok=True)


@resiliente
def loop_isca():
    import select
    saved = ler_json(ARQ_ISCA, {})
    if isinstance(saved.get("eventos"), list):
        isca["eventos"] = [e for e in saved["eventos"] if isinstance(e, dict)][:100]
    isca["total"] = saved.get("total", 0) if isinstance(saved.get("total"), int) else 0
    abertas = {}
    limite = {"min": 0, "n": 0}
    while True:
        try:
            if not conf("isca_on"):
                if abertas:
                    fechar_isca(abertas)
                    log("seguranca", "Isca na rede desligada.")
                isca.update(ativa=False, portas=[], desde=None)
                time.sleep(2)
                continue
            if not abertas:
                abertas = abrir_isca()
                isca.update(ativa=bool(abertas), portas=sorted(abertas), desde=datetime.now().strftime("%Y-%m-%d %H:%M:%S") if abertas else None)
                if abertas:
                    log("seguranca", "Isca na rede ligada nas portas " + ", ".join(map(str, sorted(abertas))) + ".")
                else:
                    time.sleep(5)
                    continue
            pronto, _, _ = select.select(list(abertas.values()), [], [], 1.0)
            for sk in pronto:
                try:
                    c, end = sk.accept()
                except OSError:
                    continue
                c.close()  # nunca lê nem responde nada: só anota quem bateu
                minuto = int(time.time() // 60)
                if limite["min"] != minuto:
                    limite.update(min=minuto, n=0)
                limite["n"] += 1
                if limite["n"] > 120:
                    continue  # inundação: segura o disco e o aviso
                r = registrar_toque(end[0], sk.getsockname()[1])
                if r:
                    log("seguranca", r["texto"])
                    if r["avisar"]:
                        avisar("Isca na rede: " + r["texto"], "seguranca")
        except Exception as e:
            fechar_isca(abertas)
            log("sistema", f"A isca na rede falhou e vai reiniciar: {str(e)[:80]}")
            time.sleep(5)


# ---- auditoria do Windows com correção em um clique ----------------------------------------
ARQ_AUDIT = os.path.join(BASE, "auditoria.json")
audit = {"quando": None, "itens": [], "erro": ""}
correcao = {"msg": "", "ok": None}
PS_AUDIT = (
    "$r=@{};"
    "try{$v=(Get-ItemProperty 'HKLM:\\SYSTEM\\CurrentControlSet\\Services\\LanmanServer\\Parameters' -ErrorAction Stop).SMB1;$r.smb1=($v -eq 1)}catch{$r.smb1=$false};"
    "try{$r.rdp=((Get-ItemProperty 'HKLM:\\SYSTEM\\CurrentControlSet\\Control\\Terminal Server').fDenyTSConnections -eq 0)}catch{};"
    "try{$v=(Get-ItemProperty 'HKLM:\\SYSTEM\\CurrentControlSet\\Control\\Terminal Server\\WinStations\\RDP-Tcp').UserAuthentication;if($v -ne $null){$r.nla=([int]$v -eq 1)}}catch{};"
    "try{$g=Get-LocalUser|?{$_.SID.Value -like '*-501'}|select -First 1;if($g){$r.guest=[bool]$g.Enabled}}catch{};"
    "try{$a=(Get-ItemProperty 'HKLM:\\SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\Policies\\Explorer' -ErrorAction Stop).NoDriveTypeAutoRun;$r.autorun=($a -ne 255)}catch{$r.autorun=$true};"
    "try{$f=@{};Get-NetFirewallProfile|%{$f[$_.Name]=[bool]$_.Enabled};$r.fw=$f}catch{};"
    "try{$r.rtp=[bool](Get-MpComputerStatus).RealTimeProtectionEnabled}catch{};"
    "try{$r.av=@(Get-CimInstance -Namespace root/SecurityCenter2 -ClassName AntiVirusProduct -ErrorAction Stop|%{$_.displayName})}catch{};"
    "try{$l=(Get-ItemProperty 'HKLM:\\SOFTWARE\\Policies\\Microsoft\\Windows NT\\DNSClient' -ErrorAction Stop).EnableMulticast;$r.llmnr=($l -ne 0)}catch{$r.llmnr=$true};"
    "$r|ConvertTo-Json -Compress -Depth 4")
_EXP = "HKLM:\\SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\Policies\\Explorer"
_DNSC = "HKLM:\\SOFTWARE\\Policies\\Microsoft\\Windows NT\\DNSClient"
_TS = "HKLM:\\SYSTEM\\CurrentControlSet\\Control\\Terminal Server"
CORRECOES = {
    "smb1": dict(nivel="ruim", ok="SMBv1 desligado", ruim="SMBv1 ligado",
                 texto="Protocolo antigo de arquivos, usado por vírus como o WannaCry.",
                 aviso="Pode pedir para reiniciar. Só impede aparelhos muito antigos (Windows XP, scanners velhos) de acessar pastas deste computador.",
                 bom=lambda e: (not e["smb1"]) if "smb1" in e else None,
                 fix="Set-ItemProperty -Path 'HKLM:\\SYSTEM\\CurrentControlSet\\Services\\LanmanServer\\Parameters' -Name SMB1 -Value 0 -Type DWord -Force", undo=None),
    "rdp": dict(nivel="aviso", ok="Área de trabalho remota desligada", ruim="Área de trabalho remota ligada",
                texto="Qualquer pessoa da rede que descobrir a senha pode controlar este computador. É um dos alvos mais atacados.",
                aviso="Se você ou a TI acessam este computador de longe, NÃO corrija.",
                bom=lambda e: (not e["rdp"]) if "rdp" in e else None,
                fix="Set-ItemProperty -Path '" + _TS + "' -Name fDenyTSConnections -Value 1 -Force",
                undo="Set-ItemProperty -Path '" + _TS + "' -Name fDenyTSConnections -Value 0 -Force"),
    "nla": dict(nivel="ruim", ok="Acesso remoto exige senha antes de conectar", ruim="Acesso remoto sem verificação prévia (NLA)",
                texto="A tela de login remoto aparece para qualquer um, o que facilita ataques de adivinhar senha e falhas antigas.",
                aviso="Computadores muito antigos podem não conseguir se conectar depois.",
                bom=lambda e: (e.get("nla") is not False) if e.get("rdp") else (True if "rdp" in e else None),
                fix="Set-ItemProperty -Path '" + _TS + "\\WinStations\\RDP-Tcp' -Name UserAuthentication -Value 1 -Force", undo=None),
    "guest": dict(nivel="aviso", ok="Conta Convidado desligada", ruim="Conta Convidado ligada",
                  texto="Permite entrar neste computador sem senha.", aviso="",
                  bom=lambda e: (not e["guest"]) if "guest" in e else None,
                  fix="Get-LocalUser|?{$_.SID.Value -like '*-501'}|Disable-LocalUser", undo=None),
    "autorun": dict(nivel="info", ok="Execução automática de pendrives desligada", ruim="Janela de execução automática (AutoPlay) ligada",
                    texto="Ao espetar um pendrive, o Windows oferece abrir ou rodar o que está nele. Não executa sozinho, mas desligar tira o risco de um clique distraído.", aviso="",
                    bom=lambda e: (not e["autorun"]) if "autorun" in e else None,
                    fix="New-Item -Path '" + _EXP + "' -Force|Out-Null;Set-ItemProperty -Path '" + _EXP + "' -Name NoDriveTypeAutoRun -Value 255 -Type DWord -Force",
                    undo="Remove-ItemProperty -Path '" + _EXP + "' -Name NoDriveTypeAutoRun -ErrorAction SilentlyContinue"),
    "fw": dict(nivel="ruim", ok="Firewall do Windows ligado", ruim="Firewall do Windows desligado",
               texto="Sem o firewall, qualquer aparelho da rede pode tentar entrar neste computador.", aviso="",
               bom=lambda e: (all(e["fw"].values())) if isinstance(e.get("fw"), dict) and e["fw"] else None,
               fix="Get-NetFirewallProfile|Set-NetFirewallProfile -Enabled True", undo=None),
    "rtp": dict(nivel="ruim", ok="Antivírus do Windows protegendo em tempo real", ruim="Proteção em tempo real do Windows desligada",
                texto="Vírus novos não são barrados quando chegam.", aviso="",
                bom=lambda e: (e["rtp"] if not [a for a in (e.get("av") or []) if "defender" not in str(a).lower() and "windows" not in str(a).lower()] else None) if "rtp" in e else None,
                fix="Set-MpPreference -DisableRealtimeMonitoring $false", undo=None),
    "llmnr": dict(nivel="aviso", ok="Resolução de nomes insegura (LLMNR) desligada", ruim="Resolução de nomes insegura (LLMNR) ligada",
                  texto="Um aparelho malicioso da rede consegue enganar este computador e roubar senhas (ataque 'envenenamento de nomes').",
                  aviso="Raramente algum programa muito antigo de rede deixa de achar computadores pelo nome.",
                  bom=lambda e: (not e["llmnr"]) if "llmnr" in e else None,
                  fix="New-Item -Path '" + _DNSC + "' -Force|Out-Null;Set-ItemProperty -Path '" + _DNSC + "' -Name EnableMulticast -Value 0 -Type DWord -Force",
                  undo="Remove-ItemProperty -Path '" + _DNSC + "' -Name EnableMulticast -ErrorAction SilentlyContinue"),
    "dns": dict(nivel="aviso", ok="DNS responde corretamente", ruim="O DNS responde por sites que não existem",
                texto="Quem faz isso pode estar redirecionando os seus acessos para páginas falsas ou anúncios. Pode ser a operadora ou um aparelho malicioso.",
                aviso="", bom=lambda e: (not e["dns_hijack"]) if "dns_hijack" in e else None, fix=None, undo=None),
}


def dns_sequestrado():
    """True se o DNS inventa resposta para nomes que não existem (sinal de sequestro). None se não deu para testar."""
    import random
    import string
    resolveu, testou = 0, 0
    for _ in range(2):
        nome = "".join(random.choice(string.ascii_lowercase) for _ in range(26)) + ".com"
        try:
            socket.gethostbyname(nome)
            resolveu += 1
            testou += 1
        except socket.gaierror as e:
            if e.errno in (getattr(socket, "EAI_NONAME", -2), 11001, -2, -5):
                testou += 1
        except OSError:
            pass
    return None if not testou else resolveu == testou


def ler_auditoria():
    """Estado real do Windows para cada item. {} se nada pôde ser lido."""
    e = {}
    if WIN:
        out = ps(PS_AUDIT, 40)
        try:
            j = json.loads(out[out.index("{"):out.rindex("}") + 1])
            if isinstance(j, dict):
                e = j
        except ValueError:
            e = {}
    if e:
        d = dns_sequestrado()
        if d is not None:
            e["dns_hijack"] = d
    return e


def avaliar_auditoria(e, feitas=()):
    """Lista de itens para a tela. Função pura."""
    it = []
    for k, c in CORRECOES.items():
        try:
            b = c["bom"](e)
        except (KeyError, TypeError, AttributeError):
            b = None
        if b is None:
            continue
        it.append({"chave": k, "bom": bool(b), "nivel": "ok" if b else c["nivel"], "titulo": c["ok"] if b else c["ruim"],
                   "texto": "" if b else c["texto"], "aviso": c["aviso"], "corrigivel": (not b) and bool(c["fix"]),
                   "desfazivel": bool(b) and bool(c["undo"]) and k in (feitas or ())})
    return it


def regressoes_auditoria(antes, depois):
    """Itens que estavam bons e pioraram (alguém ligou o acesso remoto, desligou o firewall...). Função pura."""
    ruins = {i["chave"]: i for i in depois if not i["bom"]}
    return [ruins[k] for k, b in (antes or {}).items() if b is True and k in ruins]


def verificar_auditoria():
    e = ler_auditoria()
    if not e:
        audit["erro"] = "Não consegui ler as configurações do Windows." if WIN else "A auditoria só funciona no Windows."
        return
    itens = avaliar_auditoria(e, cfg.get("correcoes_feitas") or [])
    antes = ler_json(ARQ_AUDIT, {}).get("estado")
    for i in regressoes_auditoria(antes if isinstance(antes, dict) else {}, itens):
        txt = f"{i['titulo']}. {i['texto']}"
        log("seguranca", txt)
        avisar("Segurança do Windows mudou: " + txt, "seguranca")
    salvar_json(ARQ_AUDIT, {"estado": {i["chave"]: i["bom"] for i in itens}})
    audit.update(quando=agora(), itens=itens, erro="")


def corrigir_seg(chave, desfazer=False):
    c = CORRECOES.get(chave) if isinstance(chave, str) else None
    cmd = c and (c["undo"] if desfazer else c["fix"])
    if not cmd:
        correcao.update(msg="Essa correção não existe.", ok=False)
        return
    if not WIN:
        correcao.update(msg="A correção só funciona no Windows.", ok=False)
        return
    correcao.update(msg="Confirme a janela do Windows…", ok=None)
    r = rodar_admin_ps("try{" + cmd + ";exit 0}catch{exit 1}")
    e = ler_auditoria()
    b = None
    try:
        b = c["bom"](e)
    except (KeyError, TypeError, AttributeError):
        pass
    esperado = not desfazer
    if r is None and b != esperado:
        correcao.update(msg="Você não autorizou o pedido do Windows. Nada foi alterado.", ok=False)
        return
    if b != esperado:
        correcao.update(msg="O Windows não aceitou a mudança" + (" (pode haver outro antivírus ou uma regra da empresa)." if chave == "rtp" else "."), ok=False)
        return
    feitas = [x for x in (cfg.get("correcoes_feitas") or []) if isinstance(x, str) and x != chave]
    if not desfazer:
        feitas.append(chave)
    cfg["correcoes_feitas"] = feitas
    salvar_json(ARQ_CFG, cfg, True)
    log("seguranca", f"{c['ok'] if not desfazer else 'Desfeito: ' + c['ruim']}.")
    correcao.update(msg=(c["ok"] + "." if not desfazer else "Voltou ao que era antes.") + (" Pode ser preciso reiniciar o computador." if chave in ("smb1", "nla") else ""), ok=True)
    verificar_auditoria()


@resiliente
def loop_auditoria():
    time.sleep(100)
    while True:
        em_fundo("auditoria", verificar_auditoria)
        time.sleep(30 * 60)


# ---- conexões suspeitas: quem está falando com a internet e não deveria ----------------------
ARQ_CONX = os.path.join(BASE, "conexoes_susp.json")
conx = {"quando": None, "total": 0, "suspeitas": [], "erro": ""}
LOL_RUIM = {"mshta", "wscript", "cscript", "regsvr32", "certutil"}
LOL_AVISO = {"powershell", "pwsh", "cmd", "rundll32", "bitsadmin", "installutil", "msbuild"}
PORTAS_INVASOR = {4444, 31337, 1337, 12345, 6666, 6667}
PASTAS_RISCO = re.compile(r"\\(temp|downloads|public|\$recycle\.bin)\\|\\programdata\\(?!microsoft\\)", re.I)
PS_CONEX = ("$pv='^(10\\.|127\\.|169\\.254\\.|192\\.168\\.|172\\.(1[6-9]|2\\d|3[01])\\.|::1|fe80|f[cd][0-9a-f]{2}:|0\\.0\\.0\\.0)';"
            "$m=@{};Get-Process|%{$m[[int]$_.Id]=$_};"
            "$o=@(Get-NetTCPConnection -State Established -ErrorAction Stop|?{$_.RemoteAddress -notmatch $pv}|%{$p=$m[[int]$_.OwningProcess];"
            "@{n=[string]$p.ProcessName;c=[string]$p.Path;i=[string]$_.RemoteAddress;p=[int]$_.RemotePort}});"
            "ConvertTo-Json -InputObject $o -Compress")


def avaliar_conexao(nome, caminho, porta, assinado=None):
    """Decide se uma conexão para a internet merece atenção. Devolve {nivel, motivo} ou None. Função pura."""
    n = str(nome or "").lower()
    n = n[:-4] if n.endswith(".exe") else n
    caminho = str(caminho or "")
    risco = bool(caminho and PASTAS_RISCO.search(caminho))
    if n in LOL_RUIM:
        return {"nivel": "ruim", "motivo": f"o {n} está falando com a internet. Invasores usam esse programa do Windows para baixar vírus."}
    if risco and assinado is not True:
        if porta in PORTAS_INVASOR:
            return {"nivel": "ruim", "motivo": f"um programa sem assinatura, rodando de uma pasta temporária, usa a porta {porta}, comum em ferramentas de invasores."}
        return {"nivel": "aviso", "motivo": "um programa sem assinatura digital, que roda de uma pasta onde programas normais não ficam, está falando com a internet."}
    if porta in PORTAS_INVASOR:
        return {"nivel": "aviso", "motivo": f"o programa usa a porta {porta}, comum em ferramentas de invasores (e raramente em programas normais)."}
    if n in LOL_AVISO:
        return {"nivel": "aviso", "motivo": f"o {n} está falando com a internet. É normal se foi você ou a TI; se não, investigue."}
    return None


def ler_conexoes():
    """[{n, c, i, p}] das conexões para fora da rede local, ou None se não deu para ler."""
    out = ps(PS_CONEX, 40)
    try:
        j = json.loads(out[out.index("["):out.rindex("]") + 1]) if "[" in out else ([json.loads(out[out.index("{"):out.rindex("}") + 1])] if "{" in out else [])
    except ValueError:
        return None
    return [x for x in j if isinstance(x, dict) and x.get("i")] if isinstance(j, list) else None


def assinaturas(caminhos):
    """{caminho: True se tem assinatura válida}. Só consulta os poucos caminhos suspeitos."""
    r = {}
    caminhos = list(caminhos)[:15]
    if not caminhos:
        return r
    lista = ",".join("'" + c.replace("'", "''") + "'" for c in caminhos)
    out = ps(lista + "|%{$s=Get-AuthenticodeSignature -LiteralPath $_ -ErrorAction SilentlyContinue;$_+'|'+$s.Status}", 40)
    for ln in out.splitlines():
        if "|" in ln:
            c, st = ln.rsplit("|", 1)
            r[c.strip()] = st.strip() == "Valid"
    return r


def verificar_conexoes(lista=None, sigs=None):
    lista = ler_conexoes() if lista is None else lista
    if lista is None:
        conx["erro"] = "Não consegui ler as conexões do computador." if WIN else "Só funciona no Windows."
        return []
    risco = {x.get("c") for x in lista if x.get("c") and PASTAS_RISCO.search(x["c"])}
    sigs = assinaturas(risco) if sigs is None else sigs
    achados = {}
    for x in lista:
        r = avaliar_conexao(x.get("n"), x.get("c"), x.get("p"), sigs.get(x.get("c")))
        if r:
            chave = f"{x.get('n')}|{x.get('c')}|{x.get('i')}"
            achados[chave] = {"n": str(x.get("n"))[:40], "c": str(x.get("c") or "")[:160], "i": x.get("i"), "p": x.get("p"), **r}
    vistos = ler_json(ARQ_CONX, {}).get("vistos")
    vistos = set(vistos) if isinstance(vistos, list) else set()
    novos = [k for k in achados if k not in vistos]
    for k in novos:
        a = achados[k]
        txt = f"{a['n']} → {a['i']}:{a['p']}: {a['motivo']}"
        log("seguranca", "Conexão suspeita: " + txt)
        if a["nivel"] == "ruim":
            avisar("Conexão suspeita: " + txt, "seguranca")
    salvar_json(ARQ_CONX, {"vistos": sorted(vistos | set(achados))[-300:]})
    ordem = {"ruim": 0, "aviso": 1}
    conx.update(quando=agora(), total=len(lista), erro="", suspeitas=sorted(achados.values(), key=lambda a: ordem.get(a["nivel"], 2))[:30])
    return novos


@resiliente
def loop_conexoes():
    time.sleep(130)
    while True:
        verificar_conexoes()
        time.sleep(300)


# ---- tentativas de login erradas (precisa de administrador, só quando você pedir) -------------
logons = {"quando": None, "total": 0, "itens": [], "origens": [], "locais": 0, "msg": ""}
ARQ_LOGONS_TMP = os.path.join(BASE, "logons_tmp.json")


def analisar_logons(ev):
    """Resume as tentativas de login erradas (evento 4625). Função pura."""
    por_ip, locais = {}, 0
    for e in ev if isinstance(ev, list) else []:
        if not isinstance(e, dict):
            continue
        ip = str(e.get("i") or "").strip()
        if ip in ("", "-", "::1", "127.0.0.1"):
            locais += 1
            continue
        d = por_ip.setdefault(ip, {"n": 0, "usuarios": set()})
        d["n"] += 1
        d["usuarios"].add(str(e.get("u") or "")[:30])
    origens = sorted(({"ip": ip, "n": d["n"], "usuarios": sorted(d["usuarios"])[:5]} for ip, d in por_ip.items()), key=lambda o: -o["n"])[:10]
    itens = []
    for o in origens:
        if o["n"] >= 10:
            itens.append({"nivel": "ruim", "texto": f"O aparelho {o['ip']} errou a senha {o['n']} vezes nas últimas 24 horas (contas: {', '.join(o['usuarios']) or '?'}). Isso parece alguém tentando adivinhar senhas."})
        elif o["n"] >= 3:
            itens.append({"nivel": "aviso", "texto": f"O aparelho {o['ip']} errou a senha {o['n']} vezes nas últimas 24 horas."})
    return {"total": len(ev) if isinstance(ev, list) else 0, "locais": locais, "origens": origens, "itens": itens}


def ler_logons():
    if not WIN:
        logons.update(msg="Só funciona no Windows.")
        return
    cam = ARQ_LOGONS_TMP.replace("'", "''")
    cmd = ("try{$e=@(Get-WinEvent -FilterHashtable @{LogName='Security';Id=4625;StartTime=(Get-Date).AddHours(-24)} -MaxEvents 3000 -ErrorAction Stop|%{$x=[xml]$_.ToXml();$d=@{};"
           "$x.Event.EventData.Data|%{$d[$_.Name]=$_.'#text'};@{u=[string]$d.TargetUserName;i=[string]$d.IpAddress}});$ok=$true}catch{$e=@();$ok=($_.FullyQualifiedErrorId -like '*NoMatchingEventsFound*')};"
           "@{ok=$ok;e=$e}|ConvertTo-Json -Compress -Depth 4|Set-Content -LiteralPath '" + cam + "' -Encoding UTF8;exit 0")
    logons.update(msg="Confirme a janela do Windows…")
    try:
        os.remove(ARQ_LOGONS_TMP)
    except OSError:
        pass
    r = rodar_admin_ps(cmd, 120)
    if r is None:
        logons.update(msg="Você não autorizou o pedido do Windows. Nada foi lido.")
        return
    try:
        with open(ARQ_LOGONS_TMP, encoding="utf-8-sig") as f:
            j = json.load(f)
        os.remove(ARQ_LOGONS_TMP)
    except (OSError, ValueError):
        logons.update(msg="Não consegui ler o registro de segurança do Windows.")
        return
    if not isinstance(j, dict) or not j.get("ok"):
        logons.update(msg="O Windows não deixou ler o registro de segurança.")
        return
    ev = j.get("e")
    ev = [ev] if isinstance(ev, dict) else ev if isinstance(ev, list) else []
    res = analisar_logons(ev)
    logons.update(quando=agora(), msg="", **res)
    for i in res["itens"]:
        if i["nivel"] == "ruim":
            log("seguranca", i["texto"])
            avisar(i["texto"], "seguranca")


# ---- Windows Defender: ameaças que ele encontrou ------------------------------------------
ARQ_DEF = os.path.join(BASE, "defender_vistos.json")
defender = {"quando": None, "erro": "", "ameacas": [], "novas": 0}
PS_DEF = ("try{$ErrorActionPreference='Stop';$n=@{};Get-MpThreat|%{$n[[string]$_.ThreatID]=[string]$_.ThreatName};"
          "$o=@(Get-MpThreatDetection|sort InitialDetectionTime -Descending|select -First 20|%{@{id=[string]$_.ThreatID;t=$_.InitialDetectionTime.ToString('yyyy-MM-dd HH:mm:ss');"
          "n=$n[[string]$_.ThreatID];p=[string](@($_.Resources)[0]);ok=[bool]$_.ActionSuccess}});"
          "ConvertTo-Json -InputObject @{ok=$true;a=$o} -Compress -Depth 4}catch{ConvertTo-Json -InputObject @{ok=$false} -Compress}")


def analisar_ameacas(lista, vistos):
    """Normaliza a lista do Defender e separa as que ainda não foram vistas. Função pura: (todas, novas)."""
    todas = []
    for x in lista if isinstance(lista, list) else []:
        if not isinstance(x, dict) or not x.get("id"):
            continue
        a = {"id": str(x["id"])[:30], "quando": str(x.get("t") or "")[:19], "nome": _limpa(x.get("n"), 80) or "ameaça sem nome",
             "arquivo": _limpa(re.sub(r"^\w+:_?", "", str(x.get("p") or "")), 160), "resolvida": bool(x.get("ok"))}
        a["chave"] = a["id"] + "|" + a["quando"]
        todas.append(a)
    vistos = set(vistos) if isinstance(vistos, (list, set)) else set()
    return todas, [a for a in todas if a["chave"] not in vistos]


def texto_ameaca(a):
    return (f"O Windows Defender encontrou {a['nome']}" + (f" em {a['arquivo']}" if a["arquivo"] else "") + ". "
            + ("Ele já tratou." if a["resolvida"] else "Ele NÃO conseguiu resolver sozinho: rode uma verificação completa agora."))


def verificar_defender(saida=None):
    out = ps(PS_DEF, 40) if saida is None else saida
    try:
        j = json.loads(out[out.index("{"):out.rindex("}") + 1])
    except ValueError:
        j = None
    if not isinstance(j, dict) or not j.get("ok"):
        defender.update(quando=agora(), erro="O Windows não deixou ler o histórico do Defender." if WIN else "Só funciona no Windows.")
        return []
    lista = j.get("a")
    lista = [lista] if isinstance(lista, dict) else lista
    arq = ler_json(ARQ_DEF, {})
    vistos = arq.get("vistos") if isinstance(arq.get("vistos"), list) else None
    todas, novas = analisar_ameacas(lista, vistos)
    primeira = vistos is None
    if not primeira:
        for a in novas:
            log("seguranca", texto_ameaca(a))
            avisar(texto_ameaca(a), "seguranca")
    salvar_json(ARQ_DEF, {"vistos": sorted({a["chave"] for a in todas} | set(vistos or []))[-200:]})
    defender.update(quando=agora(), erro="", ameacas=todas[:8], novas=0 if primeira else len(novas))
    return [] if primeira else novas


@resiliente
def loop_defender():
    time.sleep(200)
    while True:
        if WIN:
            verificar_defender()
        time.sleep(15 * 60)


# ---- erros do Windows (Visualizador de Eventos), explicados em português ----
# chave: (componente em minúsculas, número do evento). O mesmo número significa coisas diferentes em componentes diferentes.
# valor: (nível base, título, explicação, o que fazer, nº de ocorrências a partir do qual vira "ruim" ou None)
EVENTOS_CAT = {
    ("microsoft-windows-kernel-power", 41): ("aviso", "O computador reiniciou sem desligar direito", "Costuma ser queda de energia, travamento ou desligar no botão.", "Se repetir sem motivo, confira a tomada, a fonte de energia e a temperatura.", 3),
    ("eventlog", 6008): ("aviso", "Desligamento inesperado", "O Windows registrou que o último desligamento não foi normal.", "Se acontecer de novo, confira energia e temperatura.", 3),
    ("bugcheck", 1001): ("ruim", "Tela azul (o Windows travou e reiniciou)", "O Windows encontrou um erro grave e reiniciou para se proteger.", "Atualize os drivers e o Windows. Se repetir, pode ser memória ou disco com defeito.", 1),
    ("disk", 7): ("ruim", "Disco com setor ruim", "O Windows encontrou um bloco defeituoso no disco.", "Faça backup agora e verifique o disco. Pode ser sinal de que ele vai falhar.", 1),
    ("disk", 11): ("ruim", "Erro de comunicação com o disco", "O controlador do disco não respondeu direito.", "Confira os cabos do disco e faça backup.", 1),
    ("disk", 15): ("aviso", "Disco não ficou pronto", "O disco demorou ou falhou ao responder.", "Se for um disco externo, troque o cabo ou a porta.", 3),
    ("disk", 51): ("ruim", "Erro ao gravar ou ler no disco", "O Windows teve erro numa operação de disco.", "Faça backup agora e verifique o disco.", 1),
    ("disk", 52): ("ruim", "O disco avisa que vai falhar", "O disco previu a própria falha (SMART).", "Troque o disco o quanto antes e faça backup agora.", 1),
    ("ntfs", 55): ("ruim", "Erro no sistema de arquivos", "O Windows encontrou arquivos ou pastas corrompidos.", "Abra o Prompt como administrador e rode chkdsk, e faça backup.", 1),
    ("ntfs", 137): ("ruim", "Falha ao gravar no disco", "O Windows não conseguiu gravar dados do sistema de arquivos.", "Faça backup e verifique o disco.", 1),
    ("service control manager", 7031): ("aviso", "Um serviço do Windows parou de repente", "", "Se repetir, reinicie o serviço ou o computador; se continuar, reinstale o programa dono do serviço.", 10),
    ("service control manager", 7034): ("aviso", "Um serviço do Windows parou de repente", "", "Se repetir, reinicie o serviço ou o computador; se continuar, reinstale o programa dono do serviço.", 10),
    ("service control manager", 7023): ("aviso", "Um serviço terminou com erro", "", "Se o serviço não faz falta, pode ser ignorado; se repete muito, desative-o em Serviços.", 50),
    ("service control manager", 7000): ("aviso", "Um serviço não conseguiu iniciar", "", "Reinicie o computador; se continuar, reinstale o programa dono do serviço.", 10),
    ("service control manager", 7001): ("aviso", "Um serviço não iniciou porque depende de outro", "", "Reinicie o computador; se continuar, veja as dependências em Serviços.", 10),
    ("application error", 1000): ("aviso", "Um programa travou", "", "Se for sempre o mesmo programa, atualize ou reinstale-o.", 10),
    ("application hang", 1002): ("aviso", "Um programa parou de responder", "", "Se for sempre o mesmo programa, atualize ou reinstale-o.", 10),
    ("microsoft-windows-windowsupdateclient", 20): ("aviso", "Falha ao instalar uma atualização do Windows", "", "Tente de novo em Configurações > Windows Update. Se persistir, anote o código do erro.", None),
    ("microsoft-windows-security-spp", 8198): ("aviso", "O Windows não conseguiu ativar a licença", "O computador pode estar sem ativação válida do Windows.", "Confira em Configurações > Sistema > Ativação. Em empresa, fale com quem cuida das licenças.", None),
    ("tcpip", 4199): ("ruim", "Dois aparelhos com o mesmo endereço IP", "Outro aparelho da rede está usando o mesmo IP deste computador, e isso derruba a conexão dos dois.", "Veja na aba Aparelhos quem está com o mesmo IP e fixe endereços diferentes para eles no roteador.", 1),
    ("microsoft-windows-dhcp-client", 1002): ("aviso", "Não conseguiu endereço automático (DHCP)", "O computador não recebeu endereço IP do roteador ou do servidor da rede.", "Confira o cabo e se o roteador está ligado e distribuindo endereços.", 3),
    ("microsoft-windows-dns-client", 1014): ("info", "Falha ao resolver um nome de site (DNS)", "", "Se a internet funciona, pode ser ignorado.", None),
}
EVENTOS_RUIDO = {("microsoft-windows-distributedcom", 10016), ("microsoft-windows-distributedcom", 10010), ("microsoft-windows-distributedcom", 10001),
                 ("microsoft-windows-bitlocker-driver", 24641)}
_ORD_NIVEL = {"ruim": 0, "aviso": 1, "info": 2}


def _limpa_msg(t, n=160):
    return re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", " ", str(t or "")).strip()[:n]


def analisar_eventos(grupos):
    """grupos: [{'n': ocorrências, 'prov': componente, 'id': número, 'ultimo': 'AAAA-MM-DDTHH:MM:SS', 'msg': 1ª linha}]. Devolve (achados, outros, nivel_geral). Função pura."""
    achados, outros, vistos = [], [], {(str(g.get("prov", "")).lower(), g.get("id")) for g in grupos if isinstance(g, dict)}
    for g in grupos:
        if not isinstance(g, dict):
            continue
        try:
            n, i = max(1, int(g.get("n") or 1)), int(g.get("id"))
        except (TypeError, ValueError, OverflowError):
            continue
        prov = _limpa_msg(g.get("prov"), 60)
        chave = (prov.lower(), i)
        if chave in EVENTOS_RUIDO:
            continue
        if chave == ("eventlog", 6008) and ("microsoft-windows-kernel-power", 41) in vistos:
            continue  # é o mesmo episódio que o 41
        msg, ult = _limpa_msg(g.get("msg")), str(g.get("ultimo") or "")[:19].replace("T", " ")
        cat = EVENTOS_CAT.get(chave)
        if cat:
            nivel, titulo, expl, acao, lim = cat
            if lim is not None and n >= lim and nivel != "ruim":
                nivel = "ruim"
            texto = (expl + " " if expl else "") + (f"Detalhe do Windows: {msg}. " if msg and not expl else "") + acao
            achados.append({"nivel": nivel, "titulo": titulo, "texto": texto.strip(), "n": n, "ultimo": ult})
        elif n >= 3:
            outros.append({"nivel": "info", "titulo": f"{prov} (evento {i})", "texto": msg or "Sem descrição.", "n": n, "ultimo": ult})
    achados.sort(key=lambda a: (_ORD_NIVEL.get(a["nivel"], 3), -a["n"]))
    outros.sort(key=lambda a: -a["n"])
    geral = "ok" if not achados else ("ruim" if any(a["nivel"] == "ruim" for a in achados) else "aviso" if any(a["nivel"] == "aviso" for a in achados) else "info")
    return achados[:12], outros[:6], geral


def ler_eventos_win():
    if not WIN:
        manut["eventos"] = {"quando": agora(), "erro": "A leitura dos eventos do Windows só funciona no Windows."}
        return
    grupos, total, falhou = [], 0, 0
    for nome in ("System", "Application"):
        out = ps("$ErrorActionPreference='SilentlyContinue';$d=(Get-Date).AddDays(-7);"
                 f"$e=@(Get-WinEvent -FilterHashtable @{{LogName='{nome}';Level=1,2;StartTime=$d}} -MaxEvents 3000);"
                 "$g=$e|Group-Object ProviderName,Id|Sort-Object Count -Descending|Select-Object -First 40;"
                 "$r=@($g|%{$f=$_.Group[0];@{n=$_.Count;prov=$f.ProviderName;id=$f.Id;ultimo=$f.TimeCreated.ToString('s');msg=(($f.Message -split \"`n\")[0])}});"
                 "@{total=$e.Count;grupos=$r}|ConvertTo-Json -Compress -Depth 5", 90)
        try:
            j = json.loads(out[out.index("{"):out.rindex("}") + 1])
        except ValueError:
            falhou += 1
            continue
        gs = j.get("grupos")
        grupos += [gs] if isinstance(gs, dict) else [x for x in (gs or []) if isinstance(x, dict)]
        total += int(j.get("total") or 0)
    if falhou == 2:
        manut["eventos"] = {"quando": agora(), "erro": "Não consegui ler o Visualizador de Eventos do Windows."}
        return
    achados, outros, geral = analisar_eventos(grupos)
    manut["eventos"] = {"quando": agora(), "erro": "", "total": total, "achados": achados, "outros": outros, "nivel": geral,
                        "parcial": bool(falhou)}


@resiliente
def loop_eventos():
    """A cada 6 horas lê os erros do Windows e avisa só dos problemas graves que ainda não tinham sido avisados."""
    time.sleep(300)
    avisados = set()
    while True:
        try:
            ler_eventos_win()
            ev = manut.get("eventos") or {}
            for a in ev.get("achados", []):
                if a["nivel"] == "ruim" and a["titulo"] not in avisados:
                    avisados.add(a["titulo"])
                    txt = f"Windows deste computador: {a['titulo']} ({a['n']}x nos últimos 7 dias). {a['texto']}"
                    log("seguranca", txt)
                    avisar(txt, "seguranca")
        except Exception as e:
            log("sistema", f"A leitura dos eventos do Windows falhou: {str(e)[:80]}")
        time.sleep(6 * 3600)


RUN_KEYS = {"usuario": r"HKCU:\Software\Microsoft\Windows\CurrentVersion\Run", "sistema": r"HKLM:\Software\Microsoft\Windows\CurrentVersion\Run"}
APROVADO = r"HKCU:\Software\Microsoft\Windows\CurrentVersion\Explorer\StartupApproved\Run"


def juntar_inicio(dados):
    """Normaliza a lista de programas de inicialização lida do Windows. Função pura."""
    out = []
    for it in dados if isinstance(dados, list) else [dados]:
        if not isinstance(it, dict):
            continue
        nome = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", str(it.get("n", "")))[:80]
        if not nome or it.get("o") not in RUN_KEYS:
            continue
        cmd = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", str(it.get("c", "")))[:120]
        out.append({"nome": nome, "origem": it["o"], "comando": cmd, "ativo": not bool(it.get("d"))})
    return out


def listar_inicio():
    out = ps("$ErrorActionPreference='SilentlyContinue';$ap=Get-ItemProperty '%s';$l=@();foreach($o in @(@('usuario','%s'),@('sistema','%s'))){$k=Get-ItemProperty $o[1];"
             "if($k){$k.PSObject.Properties|?{$_.Name -notmatch '^PS'}|%%{$st=$null;if($o[0] -eq 'usuario' -and $ap){$st=$ap.($_.Name)};"
             "$l+=[pscustomobject]@{n=$_.Name;c=[string]$_.Value;o=$o[0];d=[bool]($st -and ($st[0] -band 1))}}}};@($l)|ConvertTo-Json -Compress" % (APROVADO, RUN_KEYS["usuario"], RUN_KEYS["sistema"]), 20)
    try:
        ini = min(i for i in (out.find("["), out.find("{")) if i >= 0)
        dados = json.loads(out[ini:])
    except ValueError:
        dados = []
    manut["inicio"] = {"quando": agora(), "lista": juntar_inicio(dados)}


def alternar_inicio(nome, ativar):
    """Liga/desliga um programa de inicialização do usuário (igual ao Gerenciador de Tarefas; dá para desfazer)."""
    lista = (manut.get("inicio") or {}).get("lista") or []
    if not any(x["nome"] == nome and x["origem"] == "usuario" for x in lista):
        return False
    nb = base64.b64encode(nome.encode("utf-8")).decode()
    out = ps("try{$n=[Text.Encoding]::UTF8.GetString([Convert]::FromBase64String('%s'));$k='%s';if(-not(Test-Path $k)){New-Item $k -Force|Out-Null};$b=New-Object byte[] 12;"
             "if(%s){$b[0]=3;[BitConverter]::GetBytes([DateTime]::Now.ToFileTime()).CopyTo($b,4)}else{$b[0]=2};Set-ItemProperty -Path $k -Name $n -Value $b -Type Binary -ErrorAction Stop;'OK'}catch{'ERRO'}"
             % (nb, APROVADO, "$false" if ativar else "$true"), 20)
    ok_ = "OK" in out
    if ok_:
        log("otimizacao", f"Inicialização: {nome} {'reativado' if ativar else 'desativado'}.")
        listar_inicio()
    return ok_


def somar_dados(baixou, enviou, quando=None):
    dia = quando or time.strftime("%Y-%m-%d")
    with dados_lock:
        a = uso_dados.setdefault(dia, [0, 0])
        a[0] += max(0, int(baixou))
        a[1] += max(0, int(enviou))
        for k in sorted(uso_dados)[:-120]:
            del uso_dados[k]


def resumo_dados(hoje=None):
    hoje = hoje or time.strftime("%Y-%m-%d")
    with dados_lock:
        d = {k: list(v) for k, v in uso_dados.items()}
    t = time.strptime(hoje, "%Y-%m-%d")
    dias = [time.strftime("%Y-%m-%d", time.localtime(time.mktime(t) - i * 86400 + 3600)) for i in range(13, -1, -1)]
    mes = hoje[:7]
    soma = lambda ks: [sum(d.get(k, [0, 0])[0] for k in ks), sum(d.get(k, [0, 0])[1] for k in ks)]
    return {"hoje": d.get(hoje, [0, 0]), "sete": soma(dias[-7:]), "mes": soma([k for k in d if k.startswith(mes)]),
            "dias": [{"dia": k, "baixou": d.get(k, [0, 0])[0], "enviou": d.get(k, [0, 0])[1]} for k in dias]}


# ---- diagnóstico: nota da rede, disponibilidade, causa da lentidão, horários, apps, rota -------------
diag = {"res": None, "horas": None, "apps": None, "rota": None, "ping": None}
_cache_ini = {"t": 0, "v": None}


def ts_de(txt):
    try:
        return time.mktime(time.strptime(txt[:19], "%Y-%m-%d %H:%M:%S"))
    except (ValueError, TypeError):
        return None


def inicio_monitoramento():
    """Quando começou o primeiro registro de ping (para não contar como 'fora do ar' o tempo em que nada era medido)."""
    if time.time() - _cache_ini["t"] < 300 and _cache_ini["v"]:
        return _cache_ini["v"]
    v = None
    for arq in (ARQ_PING + ".antigo", ARQ_PING):
        try:
            with open(arq, encoding="utf-8") as f:
                f.readline()
                v = ts_de(f.readline())
        except OSError:
            continue
        if v:
            break
    _cache_ini.update(t=time.time(), v=v or time.time())
    return _cache_ini["v"]


def disponibilidade(dias, qs, agora_ts=None, ini=None):
    """{pct, minutos_fora, quedas, janela_h}: tempo com internet no período, a partir da lista de quedas. Função pura."""
    fim = agora_ts or time.time()
    ini_j = max(fim - dias * 86400, ini if ini else fim - dias * 86400)
    janela = max(60.0, fim - ini_j)
    fora, n = 0.0, 0
    for q in qs:
        a = ts_de(q.get("inicio"))
        if a is None:
            continue
        b = ts_de(q.get("fim")) if q.get("fim") else fim
        if b is None:
            b = fim
        a2, b2 = max(a, ini_j), min(b, fim)
        if b2 > a2:
            fora += b2 - a2
            n += 1
    return {"pct": round(max(0.0, 100 * (1 - fora / janela)), 2), "minutos_fora": round(fora / 60), "quedas": n, "janela_h": round(janela / 3600, 1)}


def rotulo_nota(n):
    return "Excelente" if n >= 85 else "Boa" if n >= 70 else "Regular" if n >= 50 else "Ruim"


def nota_rede(c):
    """Nota 0-100 da saúde da rede e o que puxou para baixo. c: ext, perda, jit, disp7, sinal, seg, novos. Função pura."""
    partes = []
    q = qualidade_chamadas(c.get("ext"), c.get("jit"), c.get("perda"))
    if q:
        partes.append(("Conexão", 30, q[0], f"{q[1]}: {c.get('ext')} ms de resposta, {c.get('perda')}% de perda."))
    if c.get("disp7") is not None:
        pts = max(0, round(100 - (100 - c["disp7"]) * 20))
        partes.append(("Estabilidade", 20, pts, f"{c['disp7']}% do tempo online nos últimos 7 dias."))
    if c.get("sinal") is not None:
        partes.append(("Wi-Fi", 15, c["sinal"], f"Sinal de {c['sinal']}% neste computador."))
    if c.get("seg") is not None:
        partes.append(("Segurança", 25, c["seg"], f"Nota {c['seg']} na verificação de segurança."))
    nv = c.get("novos") or 0
    partes.append(("Aparelhos", 10, max(0, 100 - 20 * nv), "Todos os aparelhos conhecidos." if not nv else f"{nv} aparelho(s) novo(s) ainda sem identificar."))
    tot = sum(p[1] for p in partes)
    nota = round(sum(p[1] * p[2] for p in partes) / tot) if tot else None
    return {"nota": nota, "texto": rotulo_nota(nota) if nota is not None else "", "partes": [{"nome": n, "pts": pt, "txt": t} for n, _, pt, t in partes]}


def diagnosticar(c):
    """Descobre em que trecho está a lentidão. c: rot, rot_perda, ext, ext_perda, jit, sinal, canais, dns_troca, carga. Função pura."""
    rot, rp, ext, ep = c.get("rot"), c.get("rot_perda") or 0, c.get("ext"), c.get("ext_perda") or 0
    det, acoes = [], []
    if rot is None and rp >= 50:
        causa, nivel = "O computador não está alcançando o roteador.", "ruim"
        det.append("O roteador não responde. Pode ser Wi-Fi caído, cabo solto ou roteador travado.")
        acoes += ["Confira se o Wi-Fi está conectado ou o cabo bem encaixado.", "Desligue o roteador da tomada por 30 segundos e ligue de novo."]
    elif ext is None or ep >= 50:
        causa, nivel = "A internet está fora ou muito instável: o roteador responde, mas a saída não.", "ruim"
        det.append(f"Roteador ok ({rot} ms), mas {ep}% dos testes para a internet falharam.")
        acoes += ["Reinicie o roteador e o modem (30 segundos desligados).", "Se continuar, ligue para a operadora: o problema está do lado de fora da sua casa."]
    elif rp >= 5 or (rot is not None and rot > 30):
        causa, nivel = "O problema está entre o computador e o roteador (Wi-Fi).", "aviso"
        det.append(f"Resposta do roteador: {rot} ms com {rp}% de perda. O normal é abaixo de 10 ms.")
        if c.get("sinal") is not None and c["sinal"] < 60:
            det.append(f"O sinal do Wi-Fi está em {c['sinal']}%.")
            acoes.append("Chegue mais perto do roteador ou deixe-o em local alto e sem obstáculos.")
        if c.get("canais"):
            det.append("Há muitas redes vizinhas no mesmo canal que a sua.")
            acoes.append("Troque o canal do Wi-Fi no roteador (veja Otimização > Canais).")
        acoes.append("Se der, use cabo de rede ou a faixa de 5 GHz.")
    elif (ext is not None and rot is not None and ext - rot > 80) or ep >= 3 or (c.get("jit") or 0) > 30:
        causa, nivel = "O Wi-Fi está bom; a lentidão vem da operadora (entre o roteador e a internet).", "aviso"
        det.append(f"Roteador: {rot} ms. Internet: {ext} ms, {ep}% de perda, oscilação de {c.get('jit') or 0} ms.")
        acoes += ["Teste de novo em outro horário (veja a aba Horários).", "Se for frequente, registre os horários e reclame com a operadora."]
    elif c.get("carga") in ("C", "D"):
        causa, nivel = "A conexão fica lenta quando alguém usa muita internet (fila no roteador).", "aviso"
        det.append("Com downloads ou vídeos rodando, a resposta piora bastante.")
        acoes += ["Ative a opção QoS ou SQM no roteador, se existir.", "Evite downloads grandes durante chamadas de vídeo."]
    elif c.get("dns_troca"):
        causa, nivel = "A conexão está boa, mas o DNS está lento.", "aviso"
        det.append("Os sites demoram para começar a abrir mesmo com a rede boa.")
        acoes.append("Vá em Otimização e troque para o DNS mais rápido.")
    else:
        causa, nivel = "Não achei problema agora: a rede está saudável.", "ok"
        det.append(f"Roteador: {rot} ms · Internet: {ext} ms · Perda: {ep}%.")
        acoes.append("Se a lentidão for só em um site ou aplicativo, o problema provavelmente está nele.")
    return {"causa": causa, "nivel": nivel, "detalhes": det, "acoes": acoes, "quando": agora()}


def medidas_alvo(nome):
    with lock:
        h = list(hist.get(nome, []))
    v = [x for x in h if x is not None]
    return (round(sum(v) / len(v)) if v else None), (round(100 * (len(h) - len(v)) / len(h)) if h else 0), jitter(h)


def contexto_diag():
    rot, rp, _ = medidas_alvo("Roteador")
    ext, ep, jit = medidas_alvo("Google DNS (8.8.8.8)")
    with lock:
        novos = sum(1 for m, d in disp.items() if m != "este-pc" and d.get("novo"))
        qs = [dict(q) for q in quedas]
    ini = inicio_monitoramento()
    d7 = disponibilidade(7, qs, ini=ini)
    c = (otim.get("canais") or {})
    return ({"rot": rot, "rot_perda": rp, "ext": ext, "ext_perda": ep, "jit": jit, "sinal": info["pc"].get("sinal"),
             "canais": c.get("nivel") == "aviso", "dns_troca": "Vale trocar" in ((otim.get("dns") or {}).get("rec") or ""),
             "carga": (otim.get("carga") or {}).get("nota"), "perda": ep, "disp7": d7["pct"] if d7["janela_h"] >= 1 else None, "seg": seg.get("nota"), "novos": novos},
            {"h24": disponibilidade(1, qs, ini=ini), "d7": d7})


def calc_horarios():
    """Latência típica por hora do dia nos últimos 7 dias, lida do arquivo de pings."""
    corte = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(time.time() - 7 * 86400))
    porh = {h: [] for h in range(24)}
    falhas = {h: 0 for h in range(24)}
    for arq in (ARQ_PING + ".antigo", ARQ_PING):
        try:
            with open(arq, newline="", encoding="utf-8") as f:
                for lin in csv.reader(f):
                    if len(lin) < 3 or lin[1] != "Google DNS (8.8.8.8)" or lin[0] < corte:
                        continue
                    try:
                        h = int(lin[0][11:13])
                    except ValueError:
                        continue
                    if not 0 <= h <= 23:
                        continue
                    if lin[2] == "":
                        falhas[h] += 1
                    else:
                        try:
                            porh[h].append(float(lin[2]))
                        except ValueError:
                            pass
        except OSError:
            continue
    horas = []
    for h in range(24):
        n = len(porh[h]) + falhas[h]
        horas.append({"h": h, "n": n, "ms": round(mediana(porh[h])) if porh[h] else None, "perda": round(100 * falhas[h] / n, 1) if n else None})
    ok = [x for x in horas if x["n"] >= 30 and x["ms"] is not None]
    melhor = min(ok, key=lambda x: (x["ms"], x["perda"] or 0))["h"] if ok else None
    pior = max(ok, key=lambda x: (x["ms"], x["perda"] or 0))["h"] if len(ok) >= 3 else None
    diag["horas"] = {"quando": agora(), "horas": horas, "melhor": melhor, "pior": pior}


NOMES_APPS = {"chrome": "Google Chrome", "msedge": "Microsoft Edge", "firefox": "Firefox", "brave": "Brave", "opera": "Opera", "teams": "Microsoft Teams",
              "ms-teams": "Microsoft Teams", "discord": "Discord", "steam": "Steam", "steamwebhelper": "Steam", "spotify": "Spotify", "onedrive": "OneDrive",
              "whatsapp": "WhatsApp", "telegram": "Telegram", "zoom": "Zoom", "svchost": "Serviços do Windows", "system": "Windows (sistema)",
              "epicgameslauncher": "Epic Games", "dropbox": "Dropbox", "outlook": "Outlook", "python": "Python", "pythonw": "Sentinela", "searchhost": "Pesquisa do Windows"}


def juntar_apps(lista):
    """Soma conexões por programa e troca o nome técnico pelo nome conhecido. Função pura."""
    tot = {}
    for it in lista if isinstance(lista, list) else [lista]:
        if not isinstance(it, dict):
            continue
        n = re.sub(r"[^\w .+-]", "", str(it.get("n", "")))[:40] or "?"
        nome = NOMES_APPS.get(n.lower(), n)
        try:
            tot[nome] = tot.get(nome, 0) + max(0, int(it.get("c", 0)))
        except (TypeError, ValueError):
            pass
    return [{"nome": k, "conexoes": v} for k, v in sorted(tot.items(), key=lambda x: -x[1])[:15]]


def apps_internet():
    out = ps("$ErrorActionPreference='SilentlyContinue';$pv='^(127\\.|10\\.|192\\.168\\.|172\\.(1[6-9]|2\\d|3[01])\\.|169\\.254\\.|::1|fe80|0\\.0\\.0\\.0)';"
             "$c=Get-NetTCPConnection -State Established|?{$_.RemoteAddress -notmatch $pv};$m=@{};Get-Process|%{$m[[int]$_.Id]=$_.ProcessName};"
             "@($c|group OwningProcess|%{[pscustomobject]@{n=$(if($m.ContainsKey([int]$_.Name)){$m[[int]$_.Name]}else{'?'});c=$_.Count}})|ConvertTo-Json -Compress", 25)
    try:
        ini = out.index("[") if "[" in out[:5] else out.index("{")
        dados = json.loads(out[ini:])
    except ValueError:
        dados = []
    diag["apps"] = {"quando": agora(), "lista": juntar_apps(dados)}


def ler_tracert(texto):
    """[{n, ip, ms}] a partir da saída do tracert (inglês ou português). Função pura."""
    hops = []
    for lin in texto.splitlines():
        m = re.match(r"^\s*(\d{1,2})\s+(.*)$", lin)
        if not m:
            continue
        resto = m.group(2)
        ip = re.search(r"(\d{1,3}(?:\.\d{1,3}){3})\s*$", resto.strip())
        tempos = [1 if t.startswith("<") else int(t) for t in re.findall(r"(<?\d+)\s*ms", resto)]
        hops.append({"n": int(m.group(1)), "ip": ip.group(1) if ip else "", "ms": round(sum(tempos) / len(tempos)) if tempos else None})
    return hops


def fazer_rota(host):
    if not WIN or not HOST.match(host):
        diag["rota"] = {"host": host, "erro": "Disponível só no Windows.", "hops": [], "quando": agora()}
        return
    hops = ler_tracert(rodar(["tracert", "-d", "-h", "20", "-w", "800", host], 90))
    diag["rota"] = {"host": host, "hops": hops, "quando": agora(), "erro": "" if hops else "Não consegui traçar a rota."}
    log("otimizacao", f"Rota até {host}: {len(hops)} saltos.")


def estat_ping(amostras):
    """mín, média, máx, oscilação e perda de uma lista de tempos (None = sem resposta). Função pura."""
    ok_ = [x for x in amostras if x is not None]
    return {"enviados": len(amostras), "recebidos": len(ok_), "perda": round(100 * (len(amostras) - len(ok_)) / len(amostras), 1) if amostras else 0,
            "min": min(ok_) if ok_ else None, "med": round(sum(ok_) / len(ok_), 1) if ok_ else None, "max": max(ok_) if ok_ else None, "jitter": jitter(amostras)}


def fazer_ping(host, n=20):
    destino = info.get("gateway") if host == "roteador" else host
    if not destino:
        diag["ping"] = {"host": host, "erro": "Não encontrei o roteador.", "amostras": [], "rodando": False, "quando": agora()}
        return
    amostras = []
    for i in range(n):
        amostras.append(ping(destino, 1000))
        diag["ping"] = {"host": destino, "nome": host, "amostras": list(amostras), "total": n, "rodando": i < n - 1, "quando": agora(), "erro": "", **estat_ping(amostras)}
        time.sleep(0.25)
    log("otimizacao", f"Ping {destino}: média {diag['ping']['med']} ms, perda {diag['ping']['perda']}%.")


def autoteste():
    """Confere cada fonte de dados da Sentinela e diz o que está funcionando e o que não. ok: True/False/None (só informação)."""
    it = []
    add = lambda nome, ok_, det: it.append({"nome": nome, "ok": ok_, "detalhe": det})
    gw = info.get("gateway")
    r1 = ping(gw, 1000) if gw else None
    add("Roteador encontrado e respondendo", r1 is not None, f"{gw}: {r1} ms" if r1 is not None else ("Roteador não encontrado." if not gw else f"{gw} não respondeu."))
    pe = [ping("8.8.8.8", 1500), ping("1.1.1.1", 1500)]
    add("Internet respondendo (ping)", any(x is not None for x in pe), "Google: %s ms · Cloudflare: %s ms" % tuple("sem resposta" if x is None else x for x in pe))
    dn = consulta_dns("1.1.1.1", "google.com", 3)
    add("Consulta de DNS direta", dn is not None, f"{dn} ms" if dn is not None else "Sem resposta. O teste de DNS não vai funcionar.")
    try:
        socket.gethostbyname("google.com")
        add("DNS do sistema resolve nomes", True, "Ok.")
    except OSError as e:
        add("DNS do sistema resolve nomes", False, str(e)[:60])
    try:
        rq = urllib.request.Request(FONTES_DOWN[0], headers={"Range": "bytes=0-999", **UA})
        with urllib.request.urlopen(rq, timeout=8) as f:
            f.read(1000)
        add("Servidor do teste de velocidade alcançável", True, FONTES_DOWN[0].split("/")[2])
    except Exception as e:
        add("Servidor do teste de velocidade alcançável", False, str(e)[:70])
    if WIN:
        add("PowerShell funcionando", "OK" in ps("'OK'", 10), "Usado em segurança, DNS, limpeza e saúde do PC.")
        lk = link_pc()
        add("Placa de rede lida", bool(lk.get("rx")), f"{lk.get('nome')}: {lk.get('rx')} Mbps" if lk.get("rx") else "Não consegui ler a velocidade da placa.")
        wifi, sinal = ler_wifi(rodar(["netsh", "wlan", "show", "interfaces"], 5))
        add("Dados do Wi-Fi", True if wifi else None, f"{wifi}, sinal {sinal}%" if wifi else "Conexão por cabo: não há Wi-Fi para ler (normal).")
        add("Firewall e antivírus consultados", "True" in ps("try{(Get-NetFirewallProfile|measure).Count -gt 0}catch{'x'}", 12) or "true" in ps("try{(Get-MpComputerStatus).AMServiceEnabled}catch{'x'}", 12).lower(), "Lidos na aba Segurança.")
        ler_saude_pc()
        sp_ = manut.get("pc") or {}
        add("Saúde do PC lida (memória, discos, processador)", bool(sp_) and not sp_.get("erro") and bool(sp_.get("ram_total")),
            ("Processador %s%%." % sp_["cpu"] if sp_.get("cpu") is not None else "Leitura do processador indisponível (não é mostrada, para não inventar um valor).") if sp_ and not sp_.get("erro") else "Não consegui ler os dados do computador.")
        coletar_conexoes()
        add("Lista de conexões lida", not (ferr.get("conex") or {}).get("erro"), f"{(ferr.get('conex') or {}).get('total', 0)} conexões." if not (ferr.get("conex") or {}).get("erro") else (ferr.get("conex") or {}).get("erro", "")[:70])
        coletar_cfg_rede()
        add("Configuração das placas de rede lida", bool((ferr.get("rede") or {}).get("placas")), "Ok." if (ferr.get("rede") or {}).get("placas") else "Não consegui ler as placas de rede.")
        add("Comando de rota (tracert) disponível", bool(shutil.which("tracert")), "Usado na ferramenta de rota e na detecção de CGNAT.")
        try:
            adm = bool(ctypes.windll.shell32.IsUserAnAdmin())
        except Exception:
            adm = None
        add("Executando como administrador", None, "Sim." if adm else "Não. Está certo: só a troca automática de DNS e algumas limpezas pedem administrador, e o Windows pergunta na hora.")
    else:
        add("Funções do Windows", None, "Fora do Windows, as leituras do sistema não existem.")
    try:
        os.makedirs(BASE, exist_ok=True)
        pt = os.path.join(BASE, ".teste")
        open(pt, "w").write("ok")
        os.remove(pt)
        add("Pasta de dados gravável", True, BASE)
    except OSError as e:
        add("Pasta de dados gravável", False, str(e)[:60])
    man = baixar_manifesto()
    add("Servidor de atualizações alcançável", bool(man and man.get("versao")), f"Última versão publicada: {man['versao']}." if man and man.get("versao") else "Não consegui ler o endereço de atualizações (veja Configurações).")
    falhas = [x for x in it if x["ok"] is False]
    manut["auto"] = {"quando": agora(), "itens": it, "resumo": "Tudo funcionando." if not falhas else f"{len(falhas)} item(ns) com problema."}


def rodada_autoteste(antes):
    """Roda o autoteste e avisa só dos problemas novos. Devolve o conjunto atual de falhas."""
    autoteste()
    falhas = {x["nome"] for x in manut["auto"]["itens"] if x["ok"] is False}
    novas = falhas - antes
    if novas:
        txt = "A verificação diária encontrou problema em: " + "; ".join(sorted(novas)) + ". Abra Diagnóstico > \"A Sentinela está medindo certo?\" para ver os detalhes."
        log("sistema", txt)
        avisar(txt, "vigia")
    elif antes and not falhas:
        log("sistema", "A verificação diária voltou a passar em tudo.")
    return falhas


@resiliente
def loop_autoteste():
    """Uma vez por dia confere se as leituras e ferramentas funcionam neste computador."""
    time.sleep(180)
    antes = set()
    while True:
        try:
            antes = rodada_autoteste(antes)
        except Exception as e:
            log("sistema", f"A verificação diária falhou: {str(e)[:80]}")
        time.sleep(24 * 3600)


def montar_diag():
    c, disp_ = contexto_diag()
    return {"nota": nota_rede(c), "disp": disp_, "res": diag["res"], "horas": diag["horas"], "apps": diag["apps"], "rota": diag["rota"], "ping": diag.get("ping"), "auto": manut.get("auto")}




# ---------- serviços da empresa ----------
ARQ_SERV = os.path.join(BASE, "servicos.json")
MAX_SERV = 30
serv_est = {}     # chave -> estado atual, só na memória
serv_hist = {}    # chave -> {"desde": data, "quedas": [{"inicio", "fim"}]}, guardado em disco
serv_evt = threading.Event()
serv_ciclo = [None]


def chave_serv(s):
    return f"{str(s['host']).lower()}:{s['porta']}"


def limpar_servicos(itens):
    """Valida a lista de serviços vinda da tela. Função pura."""
    out, vistos = [], set()
    if not isinstance(itens, list):
        return out
    for e in itens[:MAX_SERV]:
        if not isinstance(e, dict):
            continue
        nome = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", str(e.get("nome", ""))).strip().lstrip("=+-@")[:30]
        host = str(e.get("host", "")).strip()
        grupo = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>&\"']", "", str(e.get("grupo", ""))).strip().lstrip("=+-@")[:20]
        try:
            porta = int(e.get("porta") or 0)
        except (TypeError, ValueError, OverflowError):
            porta = -1
        if not nome or not HOST.match(host) or not 0 <= porta <= 65535 or (host.lower(), porta) in vistos:
            continue
        vistos.add((host.lower(), porta))
        out.append({"nome": nome, "host": host, "porta": porta, "grupo": grupo})
    return out


def explicar_servico(s, motivo, rede_fora):
    host, porta = s["host"], s["porta"]
    t = {"dns": f"O nome “{host}” não foi encontrado (DNS): confira se está escrito certo ou se o servidor de nomes da empresa está no ar.",
         "porta": f"O aparelho responde, mas o serviço (porta {porta}) não: o programa do serviço parou ou um firewall está bloqueando.",
         "mudo": "O aparelho não responde: pode estar desligado, sem rede (cabo, switch ou Wi-Fi) ou com outro endereço."}.get(motivo, "Sem resposta.")
    return ("A rede toda também estava fora neste momento, então pode não ser culpa do serviço. " if rede_fora else "") + t


def checar_servico(s):
    """{'ms': latência ou None, 'motivo': '' | 'dns' | 'porta' | 'mudo'}."""
    host, porta = s["host"], s["porta"]
    ms = tcp(host, porta) if porta else ping(host)
    if ms is not None:
        return {"ms": ms, "motivo": ""}
    try:
        socket.gethostbyname(host)
    except OSError:
        return {"ms": None, "motivo": "dns"}
    return {"ms": None, "motivo": "porta" if porta and ping(host) is not None else "mudo"}


def avancar_servico(est, ms, motivo, lim, agora_t):
    """Máquina de estados de um serviço: 2 falhas seguidas = fora do ar; 3 respostas lentas seguidas = lento. Devolve evento."""
    ev = None
    est["quando"] = agora_t
    est["ms"] = ms
    est.setdefault("hist", deque(maxlen=60)).append(ms)
    if ms is not None:
        est["falhas"] = 0
        est["altos"] = est.get("altos", 0) + 1 if ms > lim else 0
        if est.get("estado") == "fora":
            ev = "voltou"
        est.update(estado="lento" if est["altos"] >= 3 else "ok", motivo="", fora_desde=None)
    else:
        est["falhas"] = est.get("falhas", 0) + 1
        est["altos"] = 0
        if est["falhas"] >= 2 and est.get("estado") != "fora":
            est.update(estado="fora", motivo=motivo, fora_desde=agora_t)
            ev = "caiu"
        elif est.get("estado") == "fora":
            est["motivo"] = motivo
        elif "estado" not in est:
            est["estado"] = "?"
    return ev


def registrar_servico(s, r, rede_fora):
    k, ev, txt, dur = chave_serv(s), None, "", ""
    with lock:
        est = serv_est.setdefault(k, {})
        h = serv_hist.setdefault(k, {"desde": agora(), "quedas": []})
        antes = est.get("fora_desde")
        ev = avancar_servico(est, r["ms"], r["motivo"], conf("lat_alta"), agora())
        if ev == "caiu":
            txt = explicar_servico(s, r["motivo"], rede_fora)
            est["txt"] = txt
            h["quedas"].append({"inicio": agora(), "fim": None})
            del h["quedas"][:-200]
        elif ev == "voltou":
            if h["quedas"] and h["quedas"][-1].get("fim") is None:
                h["quedas"][-1]["fim"] = agora()
            ini = ts_de(antes)
            dur = fmt_dur(time.time() - ini) if ini else ""
            est["txt"] = ""
        if ev or "salvo" not in est:
            est["salvo"] = True
            salvar_json(ARQ_SERV, serv_hist)
    alvo = s["host"] + (f":{s['porta']}" if s["porta"] else "")
    if ev == "caiu":
        log("servico", f"Fora do ar: {s['nome']} ({alvo}). {CAUSA}{txt}")
        avisar(f"Fora do ar: {s['nome']} ({alvo}). {txt}", "queda")
        notificar(NOME, f"{s['nome']} está fora do ar.")
    elif ev == "voltou":
        log("servico", f"Voltou: {s['nome']} ({alvo})" + (f" depois de {dur}." if dur else "."))
        avisar(f"Voltou: {s['nome']}" + (f" depois de {dur}." if dur else "."), "queda")


def fechar_orfas_serv():
    """Quedas de serviço que ficaram abertas porque a Sentinela foi fechada: encerra sem contar como tempo fora."""
    for h in serv_hist.values():
        if isinstance(h, dict):
            for q in h.get("quedas", []):
                if q.get("fim") is None:
                    q["fim"] = q.get("inicio")


def pausa_servicos(ini_ts):
    """O programa ficou parado (PC em repouso): zera as contagens e fecha as quedas abertas no início da pausa."""
    fim_txt = datetime.fromtimestamp(ini_ts).strftime(FMT_T)
    with lock:
        for k, est in serv_est.items():
            est.update(falhas=0, altos=0)
            if est.get("estado") == "fora":
                est.update(estado="?", fora_desde=None, txt="")
                h = serv_hist.get(k)
                if h and h["quedas"] and h["quedas"][-1].get("fim") is None:
                    h["quedas"][-1]["fim"] = fim_txt
        salvar_json(ARQ_SERV, serv_hist)


def resumo_servicos():
    """Dados da aba Empresa (chamar com o lock preso)."""
    out = []
    for s in conf("servicos"):
        k = chave_serv(s)
        e, h = serv_est.get(k, {}), serv_hist.get(k) or {"desde": None, "quedas": []}
        ini = ts_de(h.get("desde")) if h.get("desde") else None
        up = lambda dias: disponibilidade(dias, h["quedas"], None, ini)["pct"] if ini else None
        out.append({**s, "estado": e.get("estado", "?"), "ms": e.get("ms"), "txt": e.get("txt", ""), "fora_desde": e.get("fora_desde"),
                    "up24": up(1), "up7": up(7), "medido_min": round((time.time() - ini) / 60) if ini else 0})
    return out


@resiliente
def loop_servicos():
    with ThreadPoolExecutor(max_workers=12) as ex:
        while True:
            t0 = time.time()
            if serv_ciclo[0] and t0 - serv_ciclo[0] > 90:
                pausa_servicos(serv_ciclo[0])
            itens = list(conf("servicos"))
            if itens:
                rs = list(ex.map(checar_servico, itens))
                rede_fora = bool(quedas and quedas[-1].get("fim") is None)
                for s_, r_ in zip(itens, rs):
                    registrar_servico(s_, r_, rede_fora)
                vivos = {chave_serv(x) for x in itens}
                with lock:
                    for k in [k for k in serv_est if k not in vivos]:
                        del serv_est[k]
            serv_ciclo[0] = time.time()
            serv_evt.wait(15)
            serv_evt.clear()


# ---------- vigia do roteador ----------
PORTAS_VIGIA = [21, 22, 23, 53, 80, 443, 2323, 5555, 7547, 8080, 8443]
PORTAS_GRAVES = {21: "FTP (sem criptografia)", 23: "Telnet (sem criptografia)", 2323: "Telnet (sem criptografia)",
                 5555: "ADB (controle remoto de aparelho)", 7547: "gerência remota (TR-069)"}
DNS_CONHECIDOS = {x for v in DNS_PARES.values() for x in v}
rot_vig = {"alt": [], "quando": None, "assin": "", "rede": None}


def web_assinatura(ip):
    """Servidor e título da página do roteador (sem enviar senha nenhuma). Só para endereços da rede local."""
    try:
        if not ipaddress.ip_address(ip).is_private:
            return ""
        try:
            r = _abrir_lan(urllib.request.Request(f"http://{ip}/", headers=UA), timeout=3)
            cab, corpo = r.headers, r.read(4096)
        except urllib.error.HTTPError as e:
            cab, corpo = e.headers, e.read(4096)
    except (OSError, ValueError):
        return ""
    t = re.search(r"<title[^>]*>(.*?)</title>", corpo.decode("utf-8", "ignore"), re.I | re.S)
    return re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", " ", f"{cab.get('Server', '')}|{t.group(1).strip() if t else ''}").strip("| ")[:100]


def foto_roteador():
    """Como o roteador está agora: endereço físico, DNS entregue, portas abertas e identificação da página."""
    gw = info.get("gateway")
    if not gw:
        return None
    f = {"quando": agora(), "gw_mac": next((m for i, m in list(arp_pares) if i == gw), None)}
    a = adaptador_dns() if WIN else {}
    if a.get("i"):
        f["dns"], f["dns_fixo"] = sorted(a.get("d", [])), bool(a.get("est"))
    if varrer_liberado():
        def um(p):
            try:
                socket.create_connection((gw, p), timeout=0.7).close()
                return p
            except OSError:
                return None
        with ThreadPoolExecutor(max_workers=8) as ex:
            f["portas"] = sorted(p for p in ex.map(um, PORTAS_VIGIA) if p)
        f["web"] = web_assinatura(gw)
    return f


def comparar_fotos(base, atual):
    """Lista de mudanças entre o estado normal gravado e o de agora. Função pura."""
    alt = []
    if base.get("gw_mac") and atual.get("gw_mac") and base["gw_mac"] != atual["gw_mac"]:
        alt.append({"nivel": "ruim", "titulo": "O endereço físico do roteador mudou",
                    "detalhe": f"Era {base['gw_mac']} e agora é {atual['gw_mac']}. Pode ser troca de equipamento, ou outro aparelho se passando pelo roteador."})
    if base.get("dns") is not None and atual.get("dns") is not None and not base.get("dns_fixo") and not atual.get("dns_fixo") and set(base["dns"]) != set(atual["dns"]):
        novos = set(atual["dns"]) - set(base["dns"])
        def priv(x):
            try:
                return ipaddress.ip_address(x).is_private
            except ValueError:
                return False
        estranho = [x for x in novos if not priv(x) and x not in DNS_CONHECIDOS]
        alt.append({"nivel": "ruim" if estranho else "aviso", "titulo": "O DNS que o roteador entrega mudou",
                    "detalhe": f"Antes: {', '.join(base['dns']) or 'nenhum'}. Agora: {', '.join(atual['dns']) or 'nenhum'}. "
                               + ("Golpistas trocam o DNS do roteador para levar você a sites falsos. Se não foi você, entre no roteador, volte o DNS para automático e troque a senha do painel."
                                  if estranho else "Pode ser mudança do provedor ou do próprio roteador.")})
    if base.get("portas") is not None and atual.get("portas") is not None:
        for p in sorted(set(atual["portas"]) - set(base["portas"])):
            graves = p in PORTAS_GRAVES
            alt.append({"nivel": "ruim" if graves else "aviso", "titulo": f"Nova porta aberta no roteador: {p}",
                        "detalhe": (PORTAS_GRAVES[p] + ". " if graves else "") + "Antes essa porta estava fechada. Se você não ativou nenhum recurso novo, desligue serviços remotos (Telnet, acesso pela internet, UPnP) no roteador."})
    if base.get("web") and atual.get("web") and base["web"] != atual["web"]:
        alt.append({"nivel": "aviso", "titulo": "A identificação da página do roteador mudou",
                    "detalhe": f"Era “{base['web']}” e agora é “{atual['web']}”. Costuma ser atualização de firmware, mas também acontece se o roteador foi trocado."})
    return alt


def verificar_roteador():
    f = foto_roteador()
    if not f:
        return
    with lock:
        r = redes_conh.get(perfil["id"])
        if rot_vig["rede"] != perfil["id"]:
            rot_vig.update(alt=[], assin="", rede=perfil["id"])
        if r is None:
            return
        base = r.get("rot_base")
        if not base:
            r["rot_base"] = f
            salvar_json(ARQ_REDES, redes_conh)
            rot_vig.update(alt=[], quando=agora())
            gravou = True
        else:
            gravou = False
            for k in ("dns", "dns_fixo", "portas", "web", "gw_mac"):  # preenche o que não dava para ver na primeira vez
                if base.get(k) is None and f.get(k) is not None:
                    base[k] = f[k]
            alt = comparar_fotos(base, f)
            rot_vig.update(alt=alt, quando=agora())
    if gravou:
        log("seguranca", "Estado normal do roteador gravado (endereço físico, DNS e portas abertas). Aviso se algo mudar.")
        return
    assin = json.dumps(alt, sort_keys=True)
    if not alt:
        rot_vig["assin"] = ""
    elif assin != rot_vig["assin"]:
        rot_vig["assin"] = assin
        grave = any(a["nivel"] == "ruim" for a in alt)
        txt = "O roteador mudou: " + "; ".join(a["titulo"] for a in alt) + "."
        log("seguranca", ("ATENÇÃO: " if grave else "") + txt)
        avisar(("Atenção: " if grave else "") + txt, "seguranca")
        notificar(NOME, txt)


@resiliente
def loop_rot_vigia():
    time.sleep(90)
    while True:
        try:
            verificar_roteador()
        except Exception as e:
            log("sistema", f"Vigia do roteador: {str(e)[:80]}")
        time.sleep(1800)


# ---------- atalho de reparo ----------
ARQ_REP = os.path.join(BASE, "reparo.json")
reparo = {"quando": None, "passos": [], "antes": None, "depois": None, "texto": "", "completo": False, "reinicio": False}
NOMES_REP = {"adaptador": "Reiniciar a placa de rede", "dns": "Limpar o cache de nomes (DNS)", "arp": "Limpar a lista de endereços da rede (ARP)", "ip": "Renovar o endereço IP do computador"}


def estado_conexao():
    gw = info.get("gateway")
    r = {"roteador": ping(gw) if gw else None, "internet": ping("1.1.1.1"), "dns": False}
    ok = []

    def f():
        try:
            socket.gethostbyname("www.google.com")
            ok.append(1)
        except OSError:
            pass
    th = threading.Thread(target=f, daemon=True)
    th.start()
    th.join(6)
    r["dns"] = bool(ok)
    return r


def resumo_reparo(antes, depois, passos):
    """Explica em português o que o reparo mudou. Função pura."""
    def bem(e):
        return bool(e and e.get("roteador") is not None and e.get("internet") is not None and e.get("dns"))
    if bem(depois) and not bem(antes):
        t = "A conexão voltou a funcionar."
    elif bem(depois):
        t = "A conexão estava normal e continua normal. Se o problema é lentidão, veja a aba Diagnóstico."
    elif not depois or depois.get("roteador") is None:
        t = "O computador continua sem falar com o roteador: confira o cabo ou o Wi-Fi e reinicie o roteador (tire da tomada por 30 segundos)."
    elif depois.get("internet") is None:
        t = "O computador fala com o roteador, mas a internet não responde: o problema está fora do PC (modem ou operadora). Reiniciar o modem pode ajudar; se repetir, gere o relatório para a operadora."
    else:
        t = "Os números de internet respondem, mas os nomes de sites não: é problema de DNS. Veja Otimização > DNS."
    if any(not p.get("ok") and not p.get("ignorado") for p in passos):
        t += " Alguns passos precisam de permissão de administrador: use o Reparo completo."
    return t


def passos_admin():
    """Roda os passos que exigem administrador (o Windows pede confirmação). Devolve a lista de passos."""
    try:
        os.remove(ARQ_REP)
    except OSError:
        pass
    arq = ARQ_REP.replace("'", "''")
    cmd = ("$r=@();function P($n,$b){try{& $b|Out-Null;$script:r+=,@{n=$n;ok=$true}}catch{$script:r+=,@{n=$n;ok=$false}}};"
           "P 'dns' {Clear-DnsClientCache};"
           "P 'arp' {netsh interface ip delete arpcache|Out-Null;if($LASTEXITCODE -ne 0){throw 'x'}};"
           "P 'ip' {ipconfig /release|Out-Null;Start-Sleep 2;ipconfig /renew|Out-Null;if($LASTEXITCODE -ne 0){Start-Sleep 3;ipconfig /renew|Out-Null;if($LASTEXITCODE -ne 0){throw 'x'}}};"
           "ConvertTo-Json -InputObject @($r) -Compress|Set-Content -Path '" + arq + "' -Encoding UTF8")
    b64 = base64.b64encode(cmd.encode("utf-16-le")).decode()
    out = ps("try{$p=Start-Process -FilePath powershell -ArgumentList '-NoProfile','-NonInteractive','-EncodedCommand','%s' -Verb RunAs -Wait -PassThru -WindowStyle Hidden;"
             "'RC='+$p.ExitCode}catch{'CANCELADO'}" % b64, 120)
    if "CANCELADO" in out or "RC=" not in out:
        return [{"nome": "Reparo completo", "ok": False, "obs": "Você não autorizou o pedido do Windows."}]
    res = ler_json(ARQ_REP, [])
    passos = []
    for x in res if isinstance(res, list) else []:
        if isinstance(x, dict) and x.get("n") in NOMES_REP:
            passos.append({"nome": NOMES_REP[x["n"]], "ok": bool(x.get("ok")), "ignorado": x["n"] == "ip" and not x.get("ok"),
                           "obs": "" if x.get("ok") else ("sem DHCP (IP fixo) ou o roteador não respondeu" if x["n"] == "ip" else "o Windows recusou")})
    return passos or [{"nome": "Reparo completo", "ok": False, "obs": "Sem resposta do Windows."}]


def texto_reinicio(nome, placa_ok, voltou_em, internet_ok):
    """Resumo em português do reinício da conexão. Função pura."""
    if not placa_ok:
        return "Não consegui reiniciar a placa de rede. Se a internet continua ruim, reinicie o roteador (veja o guia abaixo)."
    p = f"Reiniciei a conexão de rede ({nome})." if nome else "Reiniciei a conexão de rede."
    if internet_ok:
        return p + (f" A internet voltou em {voltou_em} s." if voltou_em is not None else " A internet voltou.")
    return p + " A placa voltou, mas a internet ainda não respondeu. Espere um minuto; se não voltar, o problema está no roteador ou na operadora: reinicie o roteador (guia abaixo)."


def reiniciar_conexao():
    """Reinicia a placa de rede que leva à internet (o Windows pede permissão). Não mexe no roteador."""
    if not WIN:
        reparo.update(quando=agora(), passos=[], antes=None, depois=None, completo=True, reinicio=True, texto="Reiniciar a conexão só funciona no Windows.")
        return
    t0 = agora()
    antes = estado_conexao()
    try:
        os.remove(ARQ_REP)
    except OSError:
        pass
    arq = ARQ_REP.replace("'", "''")
    cmd = ("$r=@();try{$i=[int](Get-NetRoute -DestinationPrefix '0.0.0.0/0'|sort RouteMetric|select -First 1).InterfaceIndex;$a=Get-NetAdapter -InterfaceIndex $i;"
           "Restart-NetAdapter -Name $a.Name -Confirm:$false;$ok=$false;"
           "for($k=0;$k -lt 40;$k++){Start-Sleep 1;if((Get-NetAdapter -InterfaceIndex $i).Status -eq 'Up'){$ok=$true;break}};"
           "Clear-DnsClientCache;$r+=,@{n='adaptador';ok=$ok;nome=[string]$a.Name}}catch{$r+=,@{n='adaptador';ok=$false;nome=''}};"
           "ConvertTo-Json -InputObject @($r) -Compress|Set-Content -Path '" + arq + "' -Encoding UTF8")
    b64 = base64.b64encode(cmd.encode("utf-16-le")).decode()
    out = ps("try{$p=Start-Process -FilePath powershell -ArgumentList '-NoProfile','-NonInteractive','-EncodedCommand','%s' -Verb RunAs -Wait -PassThru -WindowStyle Hidden;"
             "'RC='+$p.ExitCode}catch{'CANCELADO'}" % b64, 150)
    if "CANCELADO" in out or "RC=" not in out:
        reparo.update(quando=agora(), passos=[{"nome": NOMES_REP["adaptador"], "ok": False, "obs": "Você não autorizou o pedido do Windows."}],
                      antes=antes, depois=None, completo=True, reinicio=True, texto="Nada foi alterado: o pedido de permissão do Windows foi recusado.")
        return
    res = ler_json(ARQ_REP, [])
    r0 = next((x for x in res if isinstance(x, dict) and x.get("n") == "adaptador"), {}) if isinstance(res, list) else {}
    placa_ok = bool(r0.get("ok"))
    nome = re.sub(r"[\x00-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2066-\u2069]", "", str(r0.get("nome") or ""))[:40]
    ini, voltou = time.time(), None
    while time.time() - ini < 40:
        if ping("1.1.1.1", 1000) is not None:
            voltou = int(time.time() - ini)
            break
        time.sleep(2)
    depois = estado_conexao()
    txt = texto_reinicio(nome, placa_ok, voltou, voltou is not None)
    with lock:
        for q_ in quedas:
            if q_.get("inicio", "") >= t0 and not q_.get("obs"):
                q_["obs"] = "reinicio"
        salvar_json(ARQ_Q, quedas)
    reparo.update(quando=agora(), passos=[{"nome": NOMES_REP["adaptador"], "ok": placa_ok, "obs": "" if placa_ok else "o Windows recusou ou a placa não voltou"}],
                  antes=antes, depois=depois, completo=True, reinicio=True, texto=txt)
    log("otimizacao", "Reinício da conexão: " + txt)


def reparar_conexao(completo=False):
    if not WIN:
        reparo.update(quando=agora(), passos=[], antes=None, depois=None, completo=completo, texto="O reparo só funciona no Windows.")
        return
    antes = estado_conexao()
    out = ps("try{Clear-DnsClientCache;'OK'}catch{'ERRO'}", 15)
    passos = [{"nome": NOMES_REP["dns"], "ok": "OK" in out, "obs": "" if "OK" in out else "precisa de administrador"}]
    if completo:
        passos = passos_admin()
    time.sleep(3 if completo else 1)
    depois = estado_conexao()
    txt = resumo_reparo(antes, depois, passos)
    reparo.update(quando=agora(), passos=passos, antes=antes, depois=depois, completo=completo, texto=txt)
    log("otimizacao", "Reparo da conexão: " + txt)


# ---------- o que aconteceu, e por quê ----------
FMT_T = "%Y-%m-%d %H:%M:%S"
CAUSA = "Causa provável: "
lent_est = {"alto": 0, "normal": 0, "aberta": False, "ini": None, "pico": 0, "conexao": None, "sinal": None}
ult_ciclo = [None]


def fmt_dur(seg):
    seg = max(0, int(seg))
    if seg < 60:
        return f"{seg} s"
    if seg < 3600:
        return f"{seg // 60} min" + (f" {seg % 60:02d} s" if seg < 300 and seg % 60 else "")
    return f"{seg // 3600} h {(seg % 3600) // 60:02d} min"


def dur_queda(q):
    try:
        ini = datetime.strptime(q["inicio"], FMT_T)
        fim = datetime.strptime(q["fim"], FMT_T) if q.get("fim") else datetime.now()
        return max(0, int((fim - ini).total_seconds()))
    except (KeyError, ValueError, TypeError):
        return 0


def explicar_queda(q):
    """Causa provável de uma queda, a partir do que foi medido na hora. Função pura."""
    d, aberta = dur_queda(q), not q.get("fim")
    if q.get("obs") == "fechada":
        return "A Sentinela foi fechada durante esta queda, então o fim real não é conhecido."
    if q.get("obs") == "reinicio":
        return "Você reiniciou a conexão de rede pelo painel: a queda é esperada."
    a = q.get("antes") or {}
    falhou, ok = q.get("falhou") or [], q.get("ok") or []
    txt = []
    if q.get("tipo") == "roteador":
        txt.append("O computador não conseguiu falar nem com o roteador, então o problema está entre o PC e o roteador (Wi-Fi, cabo ou o próprio roteador), não na operadora.")
        if (a.get("rot_perda") or 0) >= 20 or (a.get("rot_ms") or 0) >= 150:
            txt.append(f"Antes de cair a conexão com o roteador já estava ruim (perda de {a.get('rot_perda', 0)}%, cerca de {a.get('rot_ms') or '?'} ms): sinal fraco, interferência ou roteador sobrecarregado.")
        if q.get("conexao") == "Wi-Fi" and q.get("sinal") is not None and q["sinal"] < 40:
            txt.append(f"O sinal do Wi-Fi estava fraco ({q['sinal']}%): chegue mais perto do roteador.")
        if d < 180:
            txt.append("Queda curta: costuma ser o roteador reiniciando ou travando, ou uma oscilação do Wi-Fi.")
        else:
            txt.append("Queda longa: confira se o roteador estava ligado e o " + ("cabo de rede firme no PC e no roteador." if q.get("conexao") == "Cabo" else "sinal do Wi-Fi bom, ou se faltou energia."))
    else:
        txt.append("O roteador respondeu, mas a internet não: o problema está depois do roteador (modem, linha ou operadora).")
        so_nome = bool(falhou) and all(n.startswith("Site") for n in falhou) and any(not n.startswith("Site") and n != "Roteador" for n in ok)
        if so_nome:
            txt = ["Os números de internet (como 8.8.8.8) responderam, mas o endereço por nome não: é um problema de DNS (o tradutor de nomes). Veja Otimização > DNS."]
        else:
            if (a.get("ext_perda") or 0) >= 20:
                txt.append(f"A internet já estava instável antes de cair (perda de {a.get('ext_perda')}%).")
            if d < 120:
                txt.append("Queda curta: oscilação na operadora ou o modem reiniciando.")
            else:
                txt.append("Queda longa: se acontecer de novo, olhe as luzes do modem e gere o Relatório para a operadora (aba Velocidade).")
    if q.get("obs") == "repouso":
        txt.append("O computador entrou em repouso durante esta queda, então o fim real não é conhecido.")
    return ("Ainda em andamento. " if aberta else "") + " ".join(txt)


def explicar_lentidao(ms, conexao, sinal):
    if conexao == "Wi-Fi" and sinal is not None and sinal < 40:
        return f"o sinal do Wi-Fi está fraco ({sinal}%). Chegue mais perto do roteador."
    if conexao == "Wi-Fi":
        return "muitos aparelhos ou downloads usando a rede ao mesmo tempo, interferência de outros Wi-Fi ou distância do roteador."
    return "a rede está ocupada (downloads, vídeos ou atualizações) ou o roteador está sobrecarregado."


def _med(v):
    v = sorted(x for x in v if x is not None)
    return round(v[len(v) // 2]) if v else None


def contexto_antes():
    """Como estava a conexão nos últimos instantes antes da queda (chamar com o lock preso)."""
    r = list(hist.get("Roteador", []))[-22:-2]
    ext = [x for n, h in hist.items() if n != "Roteador" for x in list(h)[-22:-2]]
    perda = lambda h: round(100 * sum(1 for x in h if x is None) / len(h)) if h else 0
    return {"rot_perda": perda(r), "rot_ms": _med(r), "ext_perda": perda(ext), "ext_ms": _med(ext)}


def tratar_pausa(ini_ts, fim_ts):
    """O programa ficou parado (PC em repouso, suspenso ou desligado): isso não é queda da rede."""
    h0, h1 = datetime.fromtimestamp(ini_ts), datetime.fromtimestamp(fim_ts)
    with lock:
        q_est["falhas"] = 0
        lent_est.update(alto=0, normal=0, aberta=False, ini=None, pico=0)
        if quedas and quedas[-1].get("fim") is None:
            quedas[-1]["fim"], quedas[-1]["obs"] = h0.strftime(FMT_T), "repouso"
            salvar_json(ARQ_Q, quedas)
    quando = h0.strftime("%d/%m %H:%M") + " às " + h1.strftime("%H:%M")
    log("sistema", f"A rede não foi medida de {quando} ({fmt_dur((h1 - h0).total_seconds())}). {CAUSA}o computador dormiu, hibernou, foi desligado ou a Sentinela ficou fechada. Isso não conta como queda da internet.")


def fechar_quedas_orfas():
    """Se a Sentinela foi fechada no meio de uma queda, fecha o registro no último momento medido."""
    if not quedas or quedas[-1].get("fim") is not None:
        return
    ultimo_t = quedas[-1]["inicio"]
    try:
        with open(ARQ_PING, "rb") as f:
            f.seek(0, 2)
            f.seek(max(0, f.tell() - 600))
            ult = f.read().decode("utf-8", "ignore").strip().splitlines()[-1].split(",")[0]
            datetime.strptime(ult, FMT_T)
            ultimo_t = max(ultimo_t, ult)
    except (OSError, IndexError, ValueError):
        pass
    quedas[-1]["fim"], quedas[-1]["obs"] = ultimo_t, "fechada"
    salvar_json(ARQ_Q, quedas)


def vigiar_lentidao(res):
    """Registra períodos de lentidão: o roteador responde, mas devagar, por 3 rodadas seguidas."""
    ms = res.get("Roteador")
    lim = conf("lat_alta")
    msg = None
    pc_ = info.get("pc") or {}
    with lock:
        if ms is not None and ms > lim:
            lent_est["alto"] += 1
            lent_est["normal"] = 0
            lent_est["pico"] = max(lent_est["pico"], ms)
            if lent_est["alto"] == 3 and not lent_est["aberta"]:
                lent_est.update(aberta=True, ini=time.time(), conexao=pc_.get("tipo"), sinal=pc_.get("sinal"))
                msg = (f"Conexão lenta: o roteador está levando {round(ms)} ms para responder (o normal é abaixo de {lim} ms). "
                       + CAUSA + explicar_lentidao(ms, pc_.get("tipo"), pc_.get("sinal")))
        elif ms is not None:
            lent_est["normal"] += 1
            lent_est["alto"] = 0
            if lent_est["aberta"] and lent_est["normal"] >= 3:
                msg = f"Voltou ao normal depois de {fmt_dur(time.time() - (lent_est['ini'] or time.time()))}. Pior momento: {round(lent_est['pico'])} ms."
                lentidoes.append({"inicio": datetime.fromtimestamp(lent_est["ini"] or time.time()).strftime(FMT_T), "fim": agora(), "pico": round(lent_est["pico"]),
                                  "conexao": lent_est.get("conexao"), "sinal": lent_est.get("sinal")})
                del lentidoes[:-100]
                salvar_json(ARQ_LENT, lentidoes)
                lent_est.update(aberta=False, ini=None, pico=0, alto=0)
            elif not lent_est["aberta"]:
                lent_est["pico"] = 0
    if msg:
        log("lentidao", msg)


# ---------- "o que aconteceu": de quem foi a culpa ----------
QUEM = {"operadora": "Operadora", "roteador": "Roteador", "wifi": "Wi-Fi do computador", "dns": "DNS", "voce": "Você", "pc": "Computador"}


def culpado(q):
    """Aponta o lado provável de uma queda a partir do que foi medido na hora. Função pura.
    Devolve {quem, rotulo, certeza (alta/média/baixa), resumo}."""
    def r(quem, certeza, resumo):
        return {"quem": quem, "rotulo": QUEM[quem], "certeza": certeza, "resumo": resumo}
    obs = q.get("obs")
    if obs == "reinicio":
        return r("voce", "alta", "Você reiniciou a conexão de rede pelo painel.")
    if obs in ("fechada", "repouso"):
        return r("pc", "baixa", "O computador dormiu ou a Sentinela estava fechada: não dá para saber de quem foi.")
    a, d = q.get("antes") or {}, dur_queda(q)
    falhou, ok = q.get("falhou") or [], q.get("ok") or []
    if q.get("tipo") == "roteador":
        if q.get("conexao") == "Wi-Fi" and q.get("sinal") is not None and q["sinal"] < 40:
            return r("wifi", "média", f"O sinal do Wi-Fi estava fraco ({q['sinal']}%) e o computador perdeu o roteador. Não foi a operadora.")
        forte = (a.get("rot_perda") or 0) >= 20 or (a.get("rot_ms") or 0) >= 150 or d >= 180
        return r("roteador", "alta" if forte else "média", "O computador não alcançou o roteador, então a falha foi dentro da sua casa (roteador, Wi-Fi ou cabo). Não foi a operadora.")
    so_nome = bool(falhou) and all(n.startswith("Site") for n in falhou) and any(not n.startswith("Site") and n != "Roteador" for n in ok)
    if so_nome:
        return r("dns", "alta", "Os números de internet responderam, mas os nomes de sites não: o problema foi o DNS (o tradutor de nomes).")
    forte = (a.get("ext_perda") or 0) >= 20 or d >= 120
    return r("operadora", "alta" if forte else "média", "O roteador respondeu, mas a internet não: a falha foi depois do roteador (linha, modem ou operadora)."
             + ("" if forte else " Foi curta, pode ter sido o modem reiniciando."))


def resumo_ocorr(quedas_, lent_, dias, agora_dt=None):
    """Conta as ocorrências dos últimos dias por lado e escreve o veredito. Função pura."""
    agora_dt = agora_dt or datetime.now()
    ini = (agora_dt - timedelta(days=dias)).strftime(FMT_T)
    por = {k: {"n": 0, "seg": 0} for k in ("operadora", "roteador", "wifi", "dns", "voce", "pc")}
    n = seg = 0
    for q in quedas_:
        if str(q.get("inicio", "")) < ini:
            continue
        c = culpado(q)["quem"]
        d = dur_queda(q)
        por[c]["n"] += 1
        por[c]["seg"] += d
        n += 1
        seg += d
    nl = sum(1 for x in lent_ if str(x.get("inicio", "")) >= ini)
    ver_ = [("operadora", "da operadora"), ("roteador", "do roteador"), ("wifi", "do Wi-Fi do computador"), ("dns", "do DNS")]
    ativos = [(k, t) for k, t in ver_ if por[k]["n"]]
    janela = f"nos últimos {dias} dias" if dias != 1 else "nas últimas 24 horas"
    if not n and not nl:
        txt = f"Nenhuma queda nem lentidão {janela}. A rede ficou estável."
        principal = None
    else:
        partes = [f"{por[k]['n']} {t}" for k, t in ativos]
        txt = (f"{n} queda(s) {janela}" + (": " + ", ".join(partes) if partes else "") + ".") if n else f"Nenhuma queda {janela}."
        principal = max(ativos, key=lambda x: (por[x[0]]["seg"], por[x[0]]["n"]))[0] if ativos else None
        if principal and len(ativos) > 1:
            txt += f" A maior parte do tempo sem internet foi por causa {dict(ver_)[principal]}."
        elif principal:
            txt += f" Tudo veio {dict(ver_)[principal]}."
        if nl:
            txt += f" Também houve {nl} período(s) de lentidão (o roteador respondeu devagar)."
    return {"dias": dias, "quedas": n, "minutos": round(seg / 60), "por": {k: {"n": v["n"], "min": round(v["seg"] / 60)} for k, v in por.items()},
            "lentidoes": nl, "texto": txt, "principal": principal}


def montar_ocorr():
    with lock:
        qs, ls = [dict(q) for q in quedas[-100:]], [dict(x) for x in lentidoes[-100:]]
        aberta_l = dict(lent_est) if lent_est.get("aberta") else None
    itens = []
    for q in qs:
        c = culpado(q)
        aberta = not q.get("fim")
        itens.append({"kind": "queda", "inicio": q.get("inicio", ""), "fim": q.get("fim"), "dur": fmt_dur(dur_queda(q)), "aberta": aberta, "quem": c["quem"], "rotulo": c["rotulo"],
                      "certeza": c["certeza"], "resumo": c["resumo"], "porque": explicar_queda(q), "falhou": q.get("falhou") or [], "ok": q.get("ok") or [],
                      "conexao": q.get("conexao"), "sinal": q.get("sinal")})
    for x in ls:
        wf = x.get("conexao") == "Wi-Fi" and x.get("sinal") is not None and x["sinal"] < 40
        itens.append({"kind": "lentidao", "inicio": x.get("inicio", ""), "fim": x.get("fim"), "dur": fmt_dur(dur_queda(x)), "aberta": False, "quem": "wifi" if wf else "roteador",
                      "rotulo": QUEM["wifi" if wf else "roteador"], "certeza": "média", "resumo": f"O roteador levou até {x.get('pico')} ms para responder. A lentidão estava entre o computador e o roteador, não na operadora.",
                      "porque": explicar_lentidao(x.get("pico"), x.get("conexao"), x.get("sinal")), "falhou": [], "ok": [], "conexao": x.get("conexao"), "sinal": x.get("sinal")})
    if aberta_l:
        itens.append({"kind": "lentidao", "inicio": datetime.fromtimestamp(aberta_l["ini"] or time.time()).strftime(FMT_T), "fim": None, "dur": fmt_dur(time.time() - (aberta_l["ini"] or time.time())), "aberta": True,
                      "quem": "roteador", "rotulo": QUEM["roteador"], "certeza": "média", "resumo": "O roteador está respondendo devagar agora.",
                      "porque": explicar_lentidao(aberta_l.get("pico"), aberta_l.get("conexao"), aberta_l.get("sinal")), "falhou": [], "ok": [], "conexao": aberta_l.get("conexao"), "sinal": aberta_l.get("sinal")})
    itens.sort(key=lambda i: i["inicio"], reverse=True)
    return {"r1": resumo_ocorr(qs, ls, 1), "r7": resumo_ocorr(qs, ls, 7), "r30": resumo_ocorr(qs, ls, 30), "itens": itens[:60]}


# ---------- arquivos de dados: só entra o que tem o formato certo ----------
def _data_ok(t):
    try:
        datetime.strptime(t, FMT_T)
        return True
    except (TypeError, ValueError):
        return False


def _escalar(v):
    """Texto curto, número comum, booleano ou nada. Qualquer outra coisa vira None."""
    if isinstance(v, bool) or v is None:
        return v
    if isinstance(v, (int, float)):
        return v if v == v and abs(v) < 1e15 else None
    return v[:200] if isinstance(v, str) else None


def limpar_queda(q):
    """Queda do arquivo, com os tipos conferidos, ou None se estiver estragada. Função pura."""
    if not isinstance(q, dict) or not _data_ok(q.get("inicio")):
        return None
    listas = lambda v: [str(x)[:40] for x in v[:20]] if isinstance(v, list) else []
    antes = q.get("antes") if isinstance(q.get("antes"), dict) else {}
    num = lambda v: v if isinstance(v, (int, float)) and not isinstance(v, bool) and v == v and abs(v) < 1e9 else None
    sinal = num(q.get("sinal"))
    return {"inicio": q["inicio"], "fim": q["fim"] if _data_ok(q.get("fim")) else None,
            "tipo": "roteador" if q.get("tipo") == "roteador" else "internet",
            "falhou": listas(q.get("falhou")), "ok": listas(q.get("ok")),
            "antes": {k: num(antes.get(k)) for k in ("rot_perda", "rot_ms", "ext_perda", "ext_ms")},
            "conexao": q["conexao"][:20] if isinstance(q.get("conexao"), str) else None, "sinal": sinal,
            **({"obs": q["obs"]} if q.get("obs") in ("fechada", "repouso", "reinicio") else {})}


def limpar_lent(x):
    if not isinstance(x, dict) or not _data_ok(x.get("inicio")) or not _data_ok(x.get("fim")):
        return None
    num = lambda v: v if isinstance(v, (int, float)) and not isinstance(v, bool) and v == v and abs(v) < 1e9 else None
    return {"inicio": x["inicio"], "fim": x["fim"], "pico": num(x.get("pico")) or 0, "conexao": x["conexao"][:20] if isinstance(x.get("conexao"), str) else None, "sinal": num(x.get("sinal"))}


def limpar_acesso(a):
    if not isinstance(a, dict):
        return None
    return {k: str(a.get(k, ""))[:40] for k in ("quando", "tipo", "usuario", "pc")}


def limpar_lista(bruto, f, maximo):
    return [x for x in (f(i) for i in (bruto if isinstance(bruto, list) else [])) if x is not None][-maximo:]


def limpar_evento(e):
    if not isinstance(e, dict) or not isinstance(e.get("texto"), str):
        return None
    return {"quando": str(e.get("quando", ""))[:19], "tipo": str(e.get("tipo", ""))[:20], "texto": e["texto"][:800]}


def limpar_teste_vel(v):
    if not isinstance(v, dict) or not _data_ok(v.get("data")):
        return None
    return {k: _escalar(x) for k, x in v.items() if isinstance(k, str) and len(k) < 30}


def limpar_serv_hist(d):
    saida = {}
    for k, h in (d.items() if isinstance(d, dict) else []):
        if isinstance(k, str) and isinstance(h, dict):
            qs = [{"inicio": q["inicio"], "fim": q["fim"] if _data_ok(q.get("fim")) else None} for q in (h.get("quedas") if isinstance(h.get("quedas"), list) else [])
                  if isinstance(q, dict) and _data_ok(q.get("inicio"))]
            saida[k[:80]] = {"desde": h["desde"] if _data_ok(h.get("desde")) else agora(), "quedas": qs[-200:]}
    return saida


def limpar_redes(d):
    saida = {}
    for k, v in (d.items() if isinstance(d, dict) else []):
        if not (isinstance(k, str) and isinstance(v, dict)):
            continue
        v = dict(v)
        for c in ("nome", "ssid", "gw", "gw_mac", "primeira", "ultima", "senha_trocada"):
            if not isinstance(v.get(c, ""), str):
                v[c] = ""
        v["nome"] = (v.get("nome") or k)[:40]
        v["varrer"] = bool(v.get("varrer"))
        if not isinstance(v.get("lista", []), list):
            v["lista"] = []
        if "rot_base" in v and not isinstance(v["rot_base"], dict):
            v.pop("rot_base")
        saida[k[:80]] = v
    return saida


def limpar_disp(d):
    """Só aparelhos com endereço físico válido e dados do tipo certo nos campos principais."""
    saida = {}
    for m, x in (d.items() if isinstance(d, dict) else []):
        if not (isinstance(m, str) and MAC.match(m) and isinstance(x, dict)):
            continue
        x = dict(x)
        for k in ("ip", "nome", "host", "nb", "mdns", "upnp_nome", "upnp_fab", "fab", "modelo", "tipo", "tipo_motivo", "tipo_manual", "grupo", "web", "primeira", "ultima"):
            if k in x and not isinstance(x[k], str):
                x[k] = ""
        for k in ("pres", "lat_hist", "portas", "linha", "macs_antigos"):
            if k in x and not isinstance(x[k], list):
                x[k] = []
        x["ip"] = x.get("ip", "") if isinstance(x.get("ip", ""), str) else ""
        saida[m] = x
    return saida


def montar_historia(eventos_, quedas_, limite=80):
    """Junta quedas e eventos numa linha do tempo, cada item com o 'por quê' quando se sabe. Função pura."""
    itens = []
    for q in quedas_:
        d, aberta = dur_queda(q), not q.get("fim")
        onde = "do Wi-Fi/roteador" if q.get("tipo") == "roteador" else "da internet"
        itens.append({"quando": q.get("inicio", ""), "fim": q.get("fim"), "kind": "queda", "nivel": "ruim",
                      "titulo": f"Queda {onde}" + (" em andamento" if aberta else " (fim não registrado)" if q.get("obs") in ("fechada", "repouso") else f" de {fmt_dur(d)}"),
                      "porque": explicar_queda(q), "aberta": aberta})
    for e in eventos_:
        tipo, txt = e.get("tipo", ""), str(e.get("texto", ""))
        if tipo == "queda":
            continue  # já aparece acima, com a explicação
        titulo, _, porque = txt.partition(" " + CAUSA)
        nivel = "info"
        if tipo == "lentidao":
            nivel = "ok" if txt.startswith("Voltou") else "aviso"
        elif tipo == "seguranca" and any(w in txt for w in ("ATENÇÃO", "recusad", "errada", "bloqueado")):
            nivel = "ruim"
        elif tipo == "servico":
            nivel = "ok" if txt.startswith("Voltou") else "ruim"
        elif tipo == "aparelho" and "novo" in txt:
            nivel = "aviso"
        elif tipo == "velocidade" and ("falhou" in txt or "adiado" in txt):
            nivel = "aviso"
        itens.append({"quando": e.get("quando", ""), "fim": None, "kind": tipo, "nivel": nivel,
                      "titulo": titulo, "porque": porque, "aberta": False})
    itens.sort(key=lambda i: i["quando"], reverse=True)
    return itens[:limite]


def estado(sess=None):
    dg = montar_diag()
    oc = montar_ocorr()  # fora do lock: usa o mesmo lock por dentro
    dados_res = resumo_dados()
    prot = auto_protecao()
    with lock:
        ult_vel = dict(vel[-1]) if vel else None
    ana_vel = gargalo(ult_vel, conf('plano'))
    with lock:
        alv = []
        for n, h in hist.items():
            v = [x for x in h if x is not None]
            alv.append({"nome": n, "extra": n not in BASE_ALVOS, "atual": h[-1] if h else None, "pontos": list(h),
                        "media": round(sum(v) / len(v)) if v else None,
                        "max": max(v) if v else None,
                        "perda": round(100 * (len(h) - len(v)) / len(h)) if h else 0})
        return {"info": dict(info), "alvos": alv, "disp": {m: dict({k: v for k, v in d.items() if k not in ("pres", "linha")}, tipo_conf=confianca_tipo(d.get("tipo_motivo")), sit=list(situacao_aparelho(d, time.time())),
                                 linha=montar_linha(d)[:14]) for m, d in disp.items()},
                "quedas": [dict(q) for q in quedas[-50:]][::-1],
                "vel": {"analise": ana_vel, "link": _link["v"], "lista": list(vel)[::-1], "rodando": vel_estado["rodando"], "erro": vel_estado["erro"]},
                "tg": bool(cfg.get("tg_token") and cfg.get("tg_chat")), "inv": bool(cfg.get("inv_modo")), "uso": uso_resumo(),
                "eventos": eventos[-200:][::-1], "historia": montar_historia(eventos[-300:], quedas[-60:]), "servicos": resumo_servicos(), "reparo": dict(reparo), "protecao": prot,
                "eu": ({"usuario": sess["usuario"], "papel": sess["papel"], "papel_nome": PAPEIS.get(sess["papel"], ""), "trocar": bool(sess.get("trocar")),
                       "totp": any(u["nome"].lower() == sess["usuario"].lower() and u.get("totp") for u in ler_usuarios()), "ocioso": cfg.get("ocioso_min", 0)} if sess else None),
                "usuarios": usuarios_publico() if sess and sess.get("papel") == "admin" else [], "recup": bool(ler_recup()), "ajustes": {k: conf(k) for k in PADRAO},
                "versao": VERSAO, "atualizacao": dict(atualiz), "seguranca": dict(seg), "otim": resumo_otim(),
                "tipos": TIPOS_PT, "portas": PORTAS, "rede": {"id": perfil["id"], "nome": redes_conh.get(perfil["id"], {}).get("nome", ""), "varrer": varrer_liberado(), "privada": bool(info["rede"])},
                "ferr": ({"trace": ferr["trace"], "conex": ferr["conex"], "rede": ferr["rede"], "wifi": ferr["wifi"], "dns": ferr["dns"], "mtu": ferr["mtu"], "nat": ferr["nat"], "porta": ferr["porta"], "cert": ferr["cert"], "wol": ferr["wol"], "ippub": dict(ippub)} if sess and sess.get("papel") == "admin" else None), "diag": dg, "ocorr": oc, "persist": dict(persist), "saude": {"quando": saude["quando"], "problemas": list(saude["problemas"])}, "defender": dict(defender), "auditoria": dict(audit), "correcao": dict(correcao), "conexoes": dict(conx), "logons": dict(logons), "isca": {"on": bool(conf("isca_on")), "ativa": isca["ativa"], "portas": isca["portas"], "falhas": dict(isca["falhas"]), "eventos": list(isca["eventos"][:30]), "total": isca["total"], "desde": isca["desde"], "ignorados": len(cfg.get("isca_ignorar") or []), "bloqueados": [x for x in (cfg.get("bloqueados") or []) if isinstance(x, str)], "bloqueio": dict(bloqueio), "nomes": {str(k): v for k, v in PORTAS_ISCA.items()}}, "manut": {"lixo": manut["lixo"], "pc": manut["pc"], "inicio": manut["inicio"], "eventos": manut["eventos"], "dados": dados_res}, "redes": resumo_redes(), "roteador": resumo_roteador(), "limpeza": {"itens": list(limp["itens"]), "descricoes": {k: [v[0], v[2]] for k, v in LIMPEZAS.items()}, "rodando": "limpeza" in otim["rodando"]}}


bloq = {"total": 0, "log_t": 0, "pend": 0}


def registrar_bloqueio(motivo):
    """Conta tentativas suspeitas de acessar o painel e avisa no registro (no máximo 1 vez por minuto)."""
    with lock:
        bloq["total"] += 1
        bloq["pend"] += 1
        agora_t = time.time()
        if agora_t - bloq["log_t"] < 60:
            return
        n, bloq["log_t"], bloq["pend"] = bloq["pend"], agora_t, 0
    log("seguranca", f"Acesso ao painel bloqueado ({motivo}). {n} tentativa(s) no último minuto.")



PORTAS_ALTAS = {21: "FTP", 23: "Telnet", 3389: "Área de Trabalho Remota", 5900: "VNC (controle remoto)", 5985: "PowerShell remoto"}
PORTAS_NORMAIS = {135: "RPC", 139: "NetBIOS", 445: "compartilhamento de arquivos"}
_winseg = {"t": 0.0, "v": [], "rodando": False}


def avaliar_windows(j):
    """Transforma o que o Windows respondeu (firewall, antivírus, portas abertas) em itens da conferência. Só lê; nada é alterado. Função pura."""
    it = []
    if not isinstance(j, dict):
        return it
    fw = j.get("fw")
    fw = [fw] if isinstance(fw, dict) else fw if isinstance(fw, list) else []
    fw = [x for x in fw if isinstance(x, dict)]
    if fw:
        off = [str(x.get("n", "?")) for x in fw if x.get("e") not in (1, True, "True")]
        it.append(("ruim" if off else "ok", "Firewall do Windows",
                   f"Desligado no perfil: {', '.join(off)}." if off else "Ligado em todos os perfis (domínio, privado e público).",
                   "Abra Segurança do Windows → Firewall e proteção de rede e ligue." if off else ""))
    av = j.get("av")
    if isinstance(av, dict):
        if not av.get("rt"):
            it.append(("aviso", "Antivírus do Windows", "A proteção em tempo real do Microsoft Defender está desligada (ou há outro antivírus cuidando).",
                       "Se não houver outro antivírus, ligue em Segurança do Windows → Proteção contra vírus."))
        else:
            idade = av.get("idade")
            velho = isinstance(idade, int) and idade > 7
            it.append(("aviso" if velho else "ok", "Antivírus do Windows",
                       f"Ligado, mas as definições têm {idade} dias." if velho else "Proteção em tempo real ligada e definições em dia.",
                       "Rode o Windows Update." if velho else ""))
    portas = j.get("portas")
    portas = [portas] if isinstance(portas, int) else portas if isinstance(portas, list) else []
    portas = sorted({x for x in portas if isinstance(x, int)})
    if j.get("portas") is not None:
        altas = [p for p in portas if p in PORTAS_ALTAS]
        if altas:
            it.append(("aviso", "Portas abertas para a rede", "Este computador aceita conexões de outros aparelhos em: " + ", ".join(f"{p} ({PORTAS_ALTAS[p]})" for p in altas) + ".",
                       "Se não usa esse acesso remoto, desligue o serviço. Deixá-lo aberto é um risco."))
        else:
            norm = [p for p in portas if p in PORTAS_NORMAIS]
            it.append(("ok", "Portas abertas para a rede", f"{len(portas)} porta(s) aceitam conexões da rede; nenhuma de acesso remoto." + (" " + ", ".join(f"{p} ({PORTAS_NORMAIS[p]})" for p in norm) + " são normais no Windows." if norm else ""), ""))
    return it


def coletar_windows():
    out = ps("$ErrorActionPreference='SilentlyContinue';"
             "$fw=@(Get-NetFirewallProfile|ForEach-Object{@{n=[string]$_.Name;e=[int]$_.Enabled}});"
             "$m=Get-MpComputerStatus;$av=$null;if($m){$av=@{rt=[bool]$m.RealTimeProtectionEnabled;sv=[bool]$m.AMServiceEnabled;idade=[int]$m.AntivirusSignatureAge}};"
             "$po=@(Get-NetTCPConnection -State Listen|Where-Object{$_.LocalAddress -in '0.0.0.0','::'}|Select-Object -ExpandProperty LocalPort -Unique);"
             "@{fw=$fw;av=$av;portas=$po}|ConvertTo-Json -Depth 4 -Compress", 40)
    try:
        return json.loads(out)
    except ValueError:
        return None


def atualizar_winseg():
    """Confere o Windows em segundo plano, no máximo a cada 10 minutos, para não atrasar o painel."""
    if not WIN or _winseg["rodando"] or time.time() - _winseg["t"] < 600:
        return
    _winseg["rodando"] = True

    def tarefa():
        try:
            _winseg["v"] = avaliar_windows(coletar_windows())
        except Exception:
            _winseg["v"] = []
        finally:
            _winseg.update(t=time.time(), rodando=False)
    threading.Thread(target=tarefa, daemon=True).start()


_prot = {"t": 0.0, "v": []}


def auto_protecao():
    """Confere ao vivo as proteções da própria Sentinela. Dura 60 s em cache (lê arquivos)."""
    if time.time() - _prot["t"] < 60 and _prot["v"]:
        return _prot["v"]
    it = []

    def add(nivel, titulo, detalhe, dica=""):
        it.append({"nivel": nivel, "titulo": titulo, "detalhe": detalhe, **({"dica": dica} if dica else {})})
    us = ler_usuarios()
    adm_n = sum(1 for u in us if u["papel"] == "admin")
    add("ok" if us else "ruim", "Usuários e senhas",
        (f"{len(us)} usuário(s), {adm_n} administrador(es). Cada pessoa entra com a própria conta; senhas guardadas com PBKDF2 (600 mil voltas) e sal aleatório." if us
         else "Ainda não há usuários: o primeiro administrador precisa ser criado ao abrir o painel."),
        "" if us else "Abra o painel e crie o administrador.")
    add("ok" if ler_recup() else "aviso", "Chave de recuperação",
        "Existe. Só o administrador que a guardou consegue redefinir uma senha esquecida." if ler_recup() else "Ainda não existe. Sem ela, quem esquecer a senha de administrador não consegue recuperar o acesso.",
        "" if ler_recup() else "Na página Administração, gere uma chave e guarde-a em lugar seguro.")
    atualizar_winseg()
    for n_, t_, d_, di_ in _winseg["v"]:
        add(n_, t_, d_, di_)
    us2 = [u for u in us if u["papel"] == "admin"]
    com2 = sum(1 for u in us2 if u.get("totp"))
    if us2:
        add("ok" if com2 == len(us2) else "aviso", "Verificação em dois passos (administradores)",
            f"{com2} de {len(us2)} administrador(es) usam código do celular além da senha.",
            "" if com2 == len(us2) else "Em Configurações → Verificação em dois passos, cada administrador pode ativar.")
    pp = pasta_protegida()
    if pp is not None:
        add("ok" if pp else "aviso", "Pasta de arquivos da Sentinela",
            "Só o dono da conta, os Administradores do Windows e o Sistema abrem os arquivos (contas, histórico, programa)." if pp
            else "Usuários comuns do Windows ainda têm acesso à pasta da Sentinela.",
            "" if pp else "Feche e abra a Sentinela: ela ajusta as permissões sozinha. Se continuar assim, a pasta pode estar em um local compartilhado.")
    add("ok", "Acesso só neste computador", f"O painel escuta apenas em 127.0.0.1:{PORTA[0]}. Outros aparelhos da rede não conseguem abrir.")
    integ = checar_integridade()
    add("ok" if integ == "ok" else "aviso" if integ == "sem-manifesto" else "ruim", "Arquivos do programa",
        {"ok": "Os arquivos são os mesmos do instalador (nada foi alterado).", "sem-manifesto": "Sem registro de integridade (instalação manual): não dá para conferir.",
         "alterado": "Algum arquivo do programa foi alterado depois da instalação."}.get(integ, ""),
        "Reinstale pelo instalador oficial." if integ == "alterado" else "")
    url = cfg.get("url_versao") or URL_PADRAO
    add("ok" if url.startswith("https://") else "aviso", "Atualizações assinadas",
        "Só são instaladas atualizações com a assinatura digital de quem lança a versão, baixadas por https." if url.startswith("https://") else "Endereço de atualização sem https: atualizações estão desligadas.")
    if cfg.get("tg_token"):
        prot = str(cfg["tg_token"]).startswith("w:")
        add("ok" if prot else "aviso", "Token do Telegram", "Guardado criptografado com a sua conta do Windows." if prot else "Guardado sem a proteção do Windows (só o Windows protege).")
    lim = time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(time.time() - 86400))
    with ev_lock:
        erros = sum(1 for e in eventos if e.get("tipo") == "seguranca" and e.get("quando", "") >= lim and str(e.get("texto", "")).startswith(("Senha do painel errada", "Chave de recuperação errada")))
        bloqs = sum(1 for e in eventos if e.get("tipo") == "seguranca" and e.get("quando", "") >= lim and str(e.get("texto", "")).startswith("Acesso ao painel bloqueado"))
    nivel = "ok" if erros == 0 and bloqs == 0 else "aviso"
    add(nivel, "Tentativas suspeitas nas últimas 24 h",
        "Nenhuma senha errada e nenhum acesso recusado." if nivel == "ok" else f"{erros} senha(s) errada(s) e {bloqs} grupo(s) de acessos recusados. Se não foi você, troque a senha do painel.")
    _prot.update(t=time.time(), v=it)
    return it


# ---------- usuários e senhas ----------
ARQ_USU = os.path.join(BASE, "usuarios.json")
ARQ_SENHA = os.path.join(BASE, "senha.json")      # só serve para migrar a senha única das versões 7.x
SESSOES_MAX = 40             # a sessão só cai ao sair, trocar a senha, ser removida ou fechar o programa
PAINEL_SENHA_MIN, PAINEL_SENHA_MAX, PAINEL_SENHA_ITER = 8, 128, 600_000
NOME_USU = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{2,31}\Z")
PAPEIS = {"admin": "Administrador", "leitura": "Só visualizar"}
SO_LEITURA_OK = {"/api/sair", "/api/painel-trocar", "/api/tema", "/api/atividade", "/api/totp-iniciar", "/api/totp-ativar", "/api/totp-desativar"}
ROTAS_USU = {"/api/usuario-criar", "/api/usuario-remover", "/api/usuario-papel", "/api/usuario-senha", "/api/recuperacao-nova",
              "/api/sessoes-encerrar", "/api/bloqueio-liberar", "/api/usuario-totp-zerar", "/api/ocioso", "/api/aviso-login", "/api/contas-exportar", "/api/contas-importar"}
ALFA_CHAVE = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
sessoes = {}                 # token -> {"ini", "usuario", "papel", "trocar"}; só na memória
sen_lock = threading.Lock()
bloq_est = {"u": {}, "g": {"falhas": 0, "ate": 0.0}}
ARQ_BLOQ = os.path.join(BASE, "bloqueio.json")
ARQ_ACESSO = os.path.join(BASE, "acessos.json")
acessos, ac_lock = [], threading.Lock()
_ult_aviso_falha = [0.0]
TIPOS_ACESSO = {"entrou": "Entrou", "saiu": "Saiu", "falhou": "Tentativa errada", "bloqueado": "Bloqueado por erros", "recuperou": "Recuperou o acesso", "criou": "Primeiro acesso"}


def registrar_acesso(tipo, usuario, aviso=True):
    """Anota quem entrou, saiu ou errou a senha, e em qual computador. Opcionalmente avisa pelo Telegram."""
    usuario = limpar_nome_log(str(usuario or "?"))[:40]
    pc = socket.gethostname()[:40]
    with ac_lock:
        acessos.append({"quando": agora(), "tipo": tipo, "usuario": usuario, "pc": pc})
        del acessos[:-300]
        try:
            salvar_json(ARQ_ACESSO, acessos)
        except OSError:
            pass
    if not aviso or not cfg.get("aviso_login", True) or not (cfg.get("tg_token") and cfg.get("tg_chat")):
        return
    if tipo == "falhou":
        if time.time() - _ult_aviso_falha[0] < 300:
            return
        _ult_aviso_falha[0] = time.time()
    txt = {"entrou": f"{usuario} entrou na Sentinela", "saiu": f"{usuario} saiu da Sentinela", "falhou": f"Alguém errou a senha do usuário '{usuario}' na Sentinela",
           "bloqueado": f"Muitas tentativas erradas no usuário '{usuario}'", "recuperou": f"{usuario} recuperou o acesso com a chave", "criou": f"{usuario} criou o primeiro acesso"}.get(tipo)
    if txt:
        pendentes.append(f"{txt} (computador {pc}, {agora()[11:16]}).")
        del pendentes[:-20]

SENHAS_FRACAS = {"12345678", "123456789", "1234567890", "87654321", "11111111", "00000000", "password", "senha123",
                 "senha1234", "12341234", "qwertyui", "qwerty123", "abc12345", "sentinela", "sentinela1", "sentinela123",
                 "admin123", "administrador", "mudar123", "brasil123", "internet", "roteador", "a1b2c3d4"}


def ler_bloqueio(d, agora_t):
    """(falhas, até_quando) lidos do arquivo, à prova de lixo. Espera nunca passa de 15 minutos. Função pura."""
    try:
        f = int(d.get("falhas", 0)); a = float(d.get("ate", 0))
    except (TypeError, ValueError, OverflowError, AttributeError):
        return 0, 0.0
    if f < 0 or a != a:
        return 0, 0.0
    return min(f, 10000), min(a, agora_t + 900)


def salvar_bloqueio():
    try:
        vazio = bloq_est["g"]["falhas"] <= 0 and not bloq_est["u"]
        if vazio:
            if os.path.exists(ARQ_BLOQ):
                os.remove(ARQ_BLOQ)
        else:
            salvar_json(ARQ_BLOQ, {"g": dict(bloq_est["g"]), "u": {k: dict(v) for k, v in bloq_est["u"].items()}})
    except OSError:
        pass


def carregar_bloqueio():
    d = ler_json(ARQ_BLOQ, {})
    t = time.time()
    g = d.get("g") if isinstance(d.get("g"), dict) else {}
    bloq_est["g"]["falhas"], bloq_est["g"]["ate"] = ler_bloqueio(g, t)
    bloq_est["u"].clear()
    for k, v in list((d.get("u") if isinstance(d.get("u"), dict) else {}).items())[:300]:
        if isinstance(k, str) and isinstance(v, dict):
            f, a = ler_bloqueio(v, t)
            if f:
                bloq_est["u"][k[:32].lower()] = {"falhas": f, "ate": a}


def _espera(n, de):
    return 0 if n < de else min(900, 10 * 2 ** (n - de))


def checar_espera(nome_l, t):
    """Segundos de espera ainda valendo para este usuário ou para o painel todo (0 = liberado). Chamar com sen_lock."""
    for st in (bloq_est["g"], bloq_est["u"].get(nome_l)):
        if st and t < st["ate"]:
            return int(st["ate"] - t) + 1
    return 0


def registrar_falha(nome_l, t):
    """Conta uma tentativa errada. Vale igual para usuário que existe e que não existe (não dá para descobrir quem existe). Chamar com sen_lock."""
    g = bloq_est["g"]
    g["falhas"] += 1
    g["ate"] = t + _espera(g["falhas"], 8)
    u = bloq_est["u"].setdefault(nome_l, {"falhas": 0, "ate": 0.0})
    u["falhas"] += 1
    u["ate"] = t + _espera(u["falhas"], 3)
    while len(bloq_est["u"]) > 300:
        del bloq_est["u"][next(iter(bloq_est["u"]))]
    salvar_bloqueio()
    return u["falhas"], max(int(g["ate"] - t), int(u["ate"] - t), 0)


def registrar_sucesso(nome_l):
    bloq_est["g"].update(falhas=0, ate=0.0)
    bloq_est["u"].pop(nome_l, None)
    salvar_bloqueio()


def derivar_senha(senha, sal, it):
    return hashlib.pbkdf2_hmac("sha256", senha.encode("utf-8"), sal, it)


def avaliar_senha(senha):
    """Devolve '' se a senha serve, ou o motivo de não servir."""
    if not isinstance(senha, str) or len(senha) < PAINEL_SENHA_MIN:
        return f"A senha precisa ter pelo menos {PAINEL_SENHA_MIN} caracteres."
    if len(senha) > PAINEL_SENHA_MAX:
        return f"A senha pode ter no máximo {PAINEL_SENHA_MAX} caracteres."
    if senha.strip() != senha:
        return "A senha não pode começar nem terminar com espaço."
    if len(set(senha)) < 4 or senha.lower() in SENHAS_FRACAS:
        return "Essa senha é fácil demais de adivinhar. Misture letras, números e símbolos, ou use uma frase longa."
    return ""


def avaliar_senha_usuario(senha, nome):
    m = avaliar_senha(senha)
    if m:
        return m
    if nome and nome.lower() in senha.lower():
        return "A senha não pode conter o nome do usuário."
    return ""


def avaliar_nome(nome):
    return "" if isinstance(nome, str) and NOME_USU.match(nome) else "O usuário precisa ter de 3 a 32 letras, números, ponto, hífen ou sublinhado, começando por letra ou número."


def totp_codigo(segredo_b32, contador):
    """Código de 6 dígitos (RFC 6238, SHA-1, passo de 30 s), o mesmo dos aplicativos autenticadores."""
    chave = base64.b32decode(segredo_b32 + "=" * (-len(segredo_b32) % 8), casefold=True)
    h = hmac.new(chave, struct.pack(">Q", contador), "sha1").digest()
    o = h[-1] & 15
    return "%06d" % ((struct.unpack(">I", h[o:o + 4])[0] & 0x7FFFFFFF) % 1000000)


_totp_ult = {}


def totp_confere(usuario, segredo, codigo, agora_t=None):
    """Aceita o código do passo atual, do anterior ou do próximo (relógios diferentes), e cada passo só vale uma vez (um código espiado não serve de novo)."""
    c = re.sub(r"\s", "", str(codigo or ""))
    if not segredo or not re.fullmatch(r"\d{6}", c):
        return False
    n = int((agora_t if agora_t is not None else time.time()) // 30)
    for d in (0, -1, 1):
        if n + d > _totp_ult.get(usuario.lower(), -1):
            try:
                certo = secrets.compare_digest(totp_codigo(segredo, n + d), c)
            except (ValueError, TypeError):
                return False
            if certo:
                _totp_ult[usuario.lower()] = n + d
                return True
    return False


def totp_novo_segredo():
    return base64.b32encode(secrets.token_bytes(20)).decode().rstrip("=")


ROTAS_TOTP = {"/api/totp-iniciar", "/api/totp-ativar", "/api/totp-desativar"}
totp_pend = {}


def salvar_totp(nome, valor):
    with sen_lock:
        lista = ler_usuarios()
        for u in lista:
            if u["nome"].lower() == nome.lower():
                u["totp"] = valor
        gravar_usuarios(lista)


def gerir_totp(caminho, d, sess):
    """Liga e desliga a verificação em dois passos da própria conta."""
    nome = sess["usuario"]
    nl = nome.lower()
    us = next((u for u in ler_usuarios() if u["nome"].lower() == nl), None)
    if not us:
        return {"erro": "Usuário não encontrado."}
    if caminho == "/api/totp-iniciar":
        if us.get("totp"):
            return {"erro": "A verificação em dois passos já está ativa."}
        ok, espera, _ = conferir_usuario(nome, str(d.get("senha", "")))
        if not ok:
            return {"erro": "Sua senha está errada." if not espera else "Muitas tentativas seguidas: aguarde.", "espera": espera}
        seg = totp_novo_segredo()
        totp_pend[nl] = [seg, 0]
        return {"ok": True, "segredo": " ".join(seg[i:i + 4] for i in range(0, len(seg), 4)),
                "uri": f"otpauth://totp/Sentinela:{nome}?secret={seg}&issuer=Sentinela"}
    if caminho == "/api/totp-ativar":
        pd = totp_pend.get(nl)
        if not pd:
            return {"erro": "Clique em Ativar primeiro."}
        pd[1] += 1
        if pd[1] > 5:
            del totp_pend[nl]
            return {"erro": "Muitas tentativas erradas. Comece de novo."}
        if not totp_confere(nome, pd[0], d.get("codigo", "")):
            return {"erro": "Código incorreto. Confira se a hora do celular está certa e tente de novo."}
        del totp_pend[nl]
        salvar_totp(nome, proteger(pd[0]))
        log("seguranca", f"{nome} ativou a verificação em dois passos.")
        return {"ok": True}
    ok, espera, u2 = conferir_usuario(nome, str(d.get("senha", "")), str(d.get("codigo", "")), True)
    if not ok:
        if u2 and u2.get("_pede_codigo"):
            return {"erro": "Digite também o código de 6 dígitos do aplicativo."}
        return {"erro": "Senha ou código incorretos." if not espera else "Muitas tentativas seguidas: aguarde.", "espera": espera}
    salvar_totp(nome, "")
    log("seguranca", f"{nome} desativou a verificação em dois passos.")
    return {"ok": True}


def novo_usuario(nome, senha, papel, por, trocar=False):
    sal = secrets.token_bytes(16)
    return {"nome": nome, "papel": papel, "sal": sal.hex(), "it": PAINEL_SENHA_ITER, "hash": derivar_senha(senha, sal, PAINEL_SENHA_ITER).hex(),
            "criado": agora(), "ultimo": "", "trocar": bool(trocar), "por": por[:32]}


def conta_valida(u):
    """Conta limpa e conferida, ou None se vier estragada ou com valores absurdos. Função pura."""
    try:
        nome = str(u["nome"])
        if not NOME_USU.match(nome) or u.get("papel") not in PAPEIS:
            return None
        bytes.fromhex(str(u["sal"])); bytes.fromhex(str(u["hash"])); it = int(u["it"])
        if not min(100_000, PAINEL_SENHA_ITER) <= it <= 5_000_000 or not 16 <= len(str(u["sal"])) <= 128 or not 32 <= len(str(u["hash"])) <= 128:
            return None
    except (KeyError, ValueError, TypeError, AttributeError, OverflowError):
        return None
    return {"nome": nome, "papel": u["papel"], "sal": str(u["sal"]), "hash": str(u["hash"]), "it": it, "criado": str(u.get("criado", ""))[:19],
            "ultimo": str(u.get("ultimo", ""))[:19], "trocar": bool(u.get("trocar")), "por": str(u.get("por", ""))[:32], "totp": str(u.get("totp", ""))[:300]}


def ler_usuarios():
    """Contas válidas do arquivo (ignora linhas estragadas ou com valores absurdos)."""
    d = ler_json(ARQ_USU, {})
    out, vistos = [], set()
    for u in d.get("usuarios", []) if isinstance(d.get("usuarios"), list) else []:
        c = conta_valida(u) if isinstance(u, dict) else None
        if c and c["nome"].lower() not in vistos:
            vistos.add(c["nome"].lower())
            out.append(c)
    return out


def ler_recup():
    for r in (ler_json(ARQ_USU, {}).get("recup"), cfg.get("recup")):
        try:
            bytes.fromhex(str(r["sal"])); bytes.fromhex(str(r["hash"])); int(r["it"])
            return {"sal": str(r["sal"]), "hash": str(r["hash"]), "it": int(r["it"])}
        except (KeyError, ValueError, TypeError):
            continue
    return None


def gravar_usuarios(lista, recup=None):
    """Grava as contas (e a chave de recuperação, se vier uma nova). Sempre com sen_lock."""
    rec = recup if recup is not None else ler_recup()
    salvar_json(ARQ_USU, {"v": 2, "usuarios": lista, "recup": rec}, True)
    cfg["usuarios_ok"] = True
    if rec:
        cfg["recup"] = rec
    salvar_json(ARQ_CFG, cfg, True)


def nova_chave():
    """Chave de recuperação (125 bits) e o registro dela, que guarda só o hash. Devolve (chave_para_mostrar, registro)."""
    c = "".join(secrets.choice(ALFA_CHAVE) for _ in range(25))
    sal = secrets.token_bytes(16)
    return "-".join(c[i:i + 5] for i in range(0, 25, 5)), {"sal": sal.hex(), "it": PAINEL_SENHA_ITER, "hash": derivar_senha(c, sal, PAINEL_SENHA_ITER).hex()}


def chave_confere(chave, rec):
    c = re.sub(r"[\s-]", "", str(chave or "")).upper()
    if not rec or len(c) != 25 or any(x not in ALFA_CHAVE for x in c):
        return False
    return secrets.compare_digest(derivar_senha(c, bytes.fromhex(rec["sal"]), rec["it"]), bytes.fromhex(rec["hash"]))


FORMATO_CONTAS = "sentinela-contas"


def selo_contas(lista):
    return hashlib.sha256(json.dumps(lista, sort_keys=True, ensure_ascii=True).encode()).hexdigest()


def montar_arquivo_contas():
    """Arquivo para levar as contas a outro computador: nome, tipo e a senha já embaralhada (ninguém lê a senha). Não leva a verificação em dois passos."""
    us = [{k: u[k] for k in ("nome", "papel", "sal", "it", "hash", "criado", "por")} for u in ler_usuarios()]
    return {"formato": FORMATO_CONTAS, "v": 1, "criado": agora(), "de": socket.gethostname()[:40], "selo": selo_contas(us), "usuarios": us, "recup": ler_recup()}


def ler_contas_arquivo(obj):
    """(contas, chave_de_recuperação, erro). Confere formato, selo (arquivo alterado ou cortado) e cada conta. Função pura."""
    if not isinstance(obj, dict) or obj.get("formato") != FORMATO_CONTAS or obj.get("v") != 1:
        return [], None, "Este arquivo não é um arquivo de contas da Sentinela."
    bruto = obj.get("usuarios")
    if not isinstance(bruto, list) or not bruto or len(bruto) > 50:
        return [], None, "O arquivo não tem contas, ou tem mais de 50."
    try:
        if selo_contas(bruto) != obj.get("selo"):
            return [], None, "O arquivo está corrompido ou foi alterado. Gere outro no computador de origem."
    except (TypeError, ValueError):
        return [], None, "Arquivo inválido."
    lista, vistos = [], set()
    for u in bruto:
        c = conta_valida(u) if isinstance(u, dict) else None
        if not c:
            return [], None, "O arquivo tem uma conta inválida. Gere outro no computador de origem."
        if c["nome"].lower() in vistos:
            return [], None, "O arquivo tem nomes de usuário repetidos."
        vistos.add(c["nome"].lower())
        c.update(ultimo="", trocar=False, totp="")
        lista.append(c)
    rec = obj.get("recup")
    try:
        bytes.fromhex(str(rec["sal"])); bytes.fromhex(str(rec["hash"])); rec = {"sal": str(rec["sal"]), "hash": str(rec["hash"]), "it": int(rec["it"])}
    except (KeyError, ValueError, TypeError):
        rec = None
    return lista, rec, ""


def importar_contas(obj, inicial=False):
    """Soma ao painel as contas do arquivo que ainda não existem aqui (não mexe nas que já existem). 'inicial' = painel novo, sem nenhum usuário."""
    lista, rec, erro = ler_contas_arquivo(obj)
    if erro:
        return {"erro": erro}
    with sen_lock:
        atuais = ler_usuarios()
        if inicial and (atuais or modo_acesso() != "criar"):
            return {"erro": "Este painel já tem usuários. Entre e importe pela página Administração."}
        nomes = {u["nome"].lower() for u in atuais}
        novos = [u for u in lista if u["nome"].lower() not in nomes]
        if len(atuais) + len(novos) > 50:
            return {"erro": "Passaria do limite de 50 usuários."}
        if not atuais and not any(u["papel"] == "admin" for u in novos):
            return {"erro": "O arquivo não tem nenhum administrador."}
        gravar_usuarios(atuais + novos, None if ler_recup() else rec)
    log("seguranca", f"Contas importadas de outro computador: {len(novos)} nova(s), {len(lista) - len(novos)} já existia(m).")
    if novos:
        avisar(f"{len(novos)} conta(s) foram importadas de outro computador para o painel da Sentinela.", "seguranca")
    return {"ok": True, "novos": len(novos), "ja_existiam": len(lista) - len(novos)}


def migrar_senha_antiga():
    """As versões 7.x tinham uma senha única (senha.json). Ela vira o usuário 'admin', com a mesma senha."""
    if os.path.exists(ARQ_USU):
        return False
    d = ler_json(ARQ_SENHA, {})
    try:
        bytes.fromhex(str(d["sal"])); bytes.fromhex(str(d["hash"])); it = int(d["it"])
    except (KeyError, ValueError, TypeError):
        return False
    with sen_lock:
        gravar_usuarios([{"nome": "admin", "papel": "admin", "sal": str(d["sal"]), "hash": str(d["hash"]), "it": it,
                          "criado": agora(), "ultimo": "", "trocar": False, "por": "migração"}])
    try:
        os.remove(ARQ_SENHA)
    except OSError:
        pass
    log("seguranca", "A senha única das versões anteriores virou o usuário 'admin' (mesma senha).")
    return True


def modo_acesso():
    """'criar' (primeira vez), 'login' ou 'bloqueado' (o arquivo de usuários sumiu: só a chave de recuperação resolve)."""
    if ler_usuarios():
        return "login"
    # sem arquivo de contas: só a chave de recuperação reabre. Se nunca existiu chave (instalação migrada da 7.x), não há como bloquear, então volta a criar.
    return "bloqueado" if cfg.get("usuarios_ok") and ler_recup() else "criar"


def tem_usuarios():
    return bool(ler_usuarios())


tem_senha = tem_usuarios


def limpar_nome_log(n):
    return re.sub(r"[^\w.-]", "?", str(n or ""))[:32]


def conferir_usuario(nome, senha, codigo=None, exigir_codigo=False):
    """(ok, espera_em_segundos, usuário). Erro igual para usuário que não existe e senha errada; depois de 3 erros seguidos no mesmo usuário
    (ou 8 no painel todo), espera cada vez maior (até 15 min), que continua valendo se a Sentinela for reiniciada."""
    t = time.time()
    nome = str(nome or "").strip()[:32]
    nl = nome.lower()
    with sen_lock:
        esp = checar_espera(nl, t)
        if esp:
            return False, esp, None
        us = next((u for u in ler_usuarios() if u["nome"].lower() == nl), None)
        ok = False
        try:
            if isinstance(senha, str) and 0 < len(senha) <= PAINEL_SENHA_MAX:
                if us:
                    ok = secrets.compare_digest(derivar_senha(senha, bytes.fromhex(us["sal"]), us["it"]), bytes.fromhex(us["hash"]))
                else:
                    derivar_senha(senha, b"\0" * 16, PAINEL_SENHA_ITER)  # gasta o mesmo tempo, para não revelar quem existe
        except (ValueError, TypeError):
            ok = False
        if ok and exigir_codigo and us.get("totp"):
            if not str(codigo or "").strip():
                return False, 0, {"_pede_codigo": True}   # senha certa, falta o código: não conta como erro
            if not totp_confere(us["nome"], revelar(us["totp"]), codigo):
                n, espera = registrar_falha(nl, t)          # chutar o código também conta e trava
                log("seguranca", f"Senha do painel errada para '{limpar_nome_log(nome)}': código do autenticador incorreto ({n} erro(s) seguido(s)).")
                return False, espera, {"_codigo_errado": True}
        if ok:
            registrar_sucesso(nl)
            return True, 0, us
        n, espera = registrar_falha(nl, t)
    log("seguranca", f"Senha do painel errada para '{limpar_nome_log(nome)}' ({n} erro(s) seguido(s)).")
    if n in (5, 10, 20):
        avisar(f"Alguém errou a senha do usuário '{limpar_nome_log(nome)}' {n} vezes seguidas no painel da Sentinela.", "seguranca")
    return False, espera, None


def criar_sessao(nome, papel, trocar=False):
    t = secrets.token_urlsafe(32)
    with sen_lock:
        while len(sessoes) >= SESSOES_MAX:
            del sessoes[next(iter(sessoes))]
        sessoes[t] = {"ini": time.time(), "ult": time.time(), "usuario": nome, "papel": papel, "trocar": bool(trocar)}
    return t


def dados_sessao(t):
    if not t:
        return None
    with sen_lock:
        for k, v in sessoes.items():
            if secrets.compare_digest(k.encode(), t.encode()):
                lim = cfg.get("ocioso_min", 0)
                if isinstance(lim, int) and lim > 0 and time.time() - v.get("ult", v["ini"]) > lim * 60:
                    del sessoes[k]   # ficou parado além do limite que o administrador definiu
                    return None
                return dict(v)
    return None


def tocar_sessao(t):
    with sen_lock:
        for k, v in sessoes.items():
            if secrets.compare_digest(k.encode(), t.encode()):
                v["ult"] = time.time()
                return True
    return False


def sessao_valida(t, tocar=False):
    return dados_sessao(t) is not None


def encerrar_sessoes(exceto=None, usuario=None):
    with sen_lock:
        for k in [k for k, v in sessoes.items() if k != exceto and (usuario is None or v["usuario"].lower() == usuario.lower())]:
            del sessoes[k]


def ajustar_sessoes(usuario, **campos):
    with sen_lock:
        for v in sessoes.values():
            if v["usuario"].lower() == usuario.lower():
                v.update(campos)


def marcar_ultimo(nome):
    with sen_lock:
        lista = ler_usuarios()
        for u in lista:
            if u["nome"].lower() == nome.lower():
                u["ultimo"] = agora()
        gravar_usuarios(lista)


def entrar_painel(nome, senha, codigo=None):
    """Devolve (resposta, token_da_sessao_ou_None)."""
    if modo_acesso() != "login":
        return {"erro": "Ainda não há usuários neste painel."}, None
    ok, espera, us = conferir_usuario(nome, senha, codigo, True)
    if us and us.get("_pede_codigo"):
        return {"erro": "Digite o código de 6 dígitos do aplicativo autenticador.", "codigo": True}, None
    if us and us.get("_codigo_errado"):
        return {"erro": "Código incorreto." if not espera else "Muitas tentativas seguidas: aguarde.", "codigo": True, "espera": espera}, None
    if ok:
        marcar_ultimo(us["nome"])
        log("sistema", f"Entrada no painel: {us['nome']} ({PAPEIS[us['papel']]}).")
        registrar_acesso("entrou", us["nome"])
        checar_ao_entrar()
        return {"ok": True, "trocar": us["trocar"]}, criar_sessao(us["nome"], us["papel"], us["trocar"])
    registrar_acesso("bloqueado" if espera else "falhou", str(nome or "")[:40])
    if espera:
        return {"erro": "Muitas tentativas seguidas: aguarde.", "espera": espera}, None
    return {"erro": "Usuário ou senha incorretos."}, None


def criar_primeiro_admin(nome, senha, confirma):
    """Só funciona na primeira vez. Depois, só um administrador cria contas."""
    nome = str(nome or "").strip()
    with sen_lock:  # verificar e gravar numa vez só: dois pedidos ao mesmo tempo não criam dois administradores
        if modo_acesso() != "criar":
            return {"erro": "Este painel já tem usuários. Peça a um administrador para criar o seu."}, None
        m = avaliar_nome(nome) or ("As duas senhas não são iguais." if senha != confirma else "") or avaliar_senha_usuario(senha, nome)
        if m:
            return {"erro": m}, None
        chave, rec = nova_chave()
        gravar_usuarios([novo_usuario(nome, senha, "admin", "instalação")], rec)
    log("seguranca", f"Primeiro administrador criado: {nome}.")
    registrar_acesso("criou", nome)
    return {"ok": True, "chave": chave}, criar_sessao(nome, "admin")


def trocar_senha_usuario(nome, atual, nova, confirma, manter=None):
    ok, espera, us = conferir_usuario(nome, atual)
    if not ok:
        return {"erro": "A senha atual está errada." if not espera else "Muitas tentativas seguidas: aguarde.", "espera": espera}
    if nova != confirma:
        return {"erro": "As duas senhas novas não são iguais."}
    if nova == atual:
        return {"erro": "A senha nova precisa ser diferente da atual."}
    m = avaliar_senha_usuario(nova, us["nome"])
    if m:
        return {"erro": m}
    with sen_lock:
        lista = ler_usuarios()
        for u in lista:
            if u["nome"].lower() == us["nome"].lower():
                u.update({k: v for k, v in novo_usuario(u["nome"], nova, u["papel"], u["por"]).items() if k in ("sal", "it", "hash")}, trocar=False)
        gravar_usuarios(lista)
    ajustar_sessoes(us["nome"], trocar=False)
    encerrar_sessoes(manter, us["nome"])
    log("seguranca", f"{us['nome']} trocou a própria senha. As outras sessões dele foram encerradas.")
    return {"ok": True}


def recuperar_acesso(chave, nome, nova, confirma):
    """Redefine a senha de um usuário (ou recria o administrador, se o arquivo sumiu) com a chave de recuperação. Gera uma chave nova."""
    t = time.time()
    nome = str(nome or "").strip()[:32]
    nl = nome.lower()
    with sen_lock:
        esp = checar_espera(nl, t)
        if esp:
            return {"erro": "Muitas tentativas seguidas: aguarde.", "espera": esp}, None
        if not chave_confere(chave, ler_recup()):
            n, espera = registrar_falha(nl, t)
            log("seguranca", f"Chave de recuperação errada ({n} erro(s) seguido(s)).")
            if n in (3, 5, 10):
                avisar(f"Alguém errou a chave de recuperação do painel da Sentinela {n} vezes.", "seguranca")
            return {"erro": "Chave de recuperação incorreta.", "espera": espera}, None
        lista = ler_usuarios()
        us = next((u for u in lista if u["nome"].lower() == nl), None)
        if lista and not us:
            return {"erro": "Esse usuário não existe."}, None
        if nova != confirma:
            return {"erro": "As duas senhas não são iguais."}, None
        m = avaliar_nome(nome) or avaliar_senha_usuario(nova, nome)
        if m:
            return {"erro": m}, None
        chave_nova, rec = nova_chave()
        if us:
            us.update({k: v for k, v in novo_usuario(us["nome"], nova, us["papel"], us["por"]).items() if k in ("sal", "it", "hash")}, trocar=False)
            us["totp"] = ""   # quem perdeu a senha pode ter perdido o celular: o 2FA é desligado e pode ser ligado de novo
            papel, nome_ok = us["papel"], us["nome"]
        else:
            lista = [novo_usuario(nome, nova, "admin", "recuperação")]
            papel, nome_ok = "admin", nome
        gravar_usuarios(lista, rec)
        registrar_sucesso(nl)
    encerrar_sessoes(usuario=nome_ok)
    log("seguranca", f"Acesso recuperado com a chave de recuperação: {nome_ok}.")
    registrar_acesso("recuperou", nome_ok, False)
    avisar(f"A senha do usuário '{nome_ok}' foi redefinida com a chave de recuperação do painel.", "seguranca")
    return {"ok": True, "chave": chave_nova}, criar_sessao(nome_ok, papel)


def gerir_usuarios(caminho, d, sess):
    """Criar, remover e mudar contas. Só administrador, e sempre com a senha dele de novo."""
    adm = sess["usuario"]
    ok, espera, _ = conferir_usuario(adm, str(d.get("senha_admin", "")))
    if not ok:
        return {"erro": "Sua senha está errada." if not espera else "Muitas tentativas seguidas: aguarde.", "espera": espera}
    nome = str(d.get("nome", "")).strip()
    if caminho == "/api/recuperacao-nova":
        chave, rec = nova_chave()
        with sen_lock:
            gravar_usuarios(ler_usuarios(), rec)
        log("seguranca", f"{adm} gerou uma nova chave de recuperação.")
        return {"ok": True, "chave": chave}
    if caminho == "/api/contas-exportar":
        arq = montar_arquivo_contas()
        log("seguranca", f"{adm} exportou as contas para levar a outro computador.")
        avisar(f"{adm} baixou o arquivo de contas do painel da Sentinela.", "seguranca")
        return {"ok": True, "arquivo": arq}
    if caminho == "/api/contas-importar":
        return importar_contas(d.get("arquivo"))
    if caminho == "/api/aviso-login":
        cfg["aviso_login"] = bool(d.get("on"))
        salvar_json(ARQ_CFG, cfg, True)
        log("seguranca", f"{adm} " + ("ligou" if cfg["aviso_login"] else "desligou") + " o aviso de cada entrada pelo Telegram.")
        return {"ok": True}
    if caminho == "/api/ocioso":
        try:
            m = int(d.get("minutos", 0))
        except (TypeError, ValueError, OverflowError):
            m = -1
        if not 0 <= m <= 480:
            return {"erro": "Use de 0 (desligado) a 480 minutos."}
        cfg["ocioso_min"] = m
        salvar_json(ARQ_CFG, cfg, True)
        log("seguranca", f"{adm} " + (f"ligou a saída automática por inatividade: {m} min." if m else "desligou a saída automática por inatividade."))
        return {"ok": True}
    if caminho == "/api/sessoes-encerrar":
        if nome.lower() == adm.lower():
            return {"erro": "Para encerrar a sua própria sessão, use Sair."}
        encerrar_sessoes(usuario=nome)
        log("seguranca", f"{adm} encerrou as sessões de {limpar_nome_log(nome)}.")
        return {"ok": True}
    if caminho == "/api/bloqueio-liberar":
        with sen_lock:
            bloq_est["u"].pop(nome.lower(), None)
            bloq_est["g"].update(falhas=0, ate=0.0)
            salvar_bloqueio()
        log("seguranca", f"{adm} liberou o bloqueio de tentativas de {limpar_nome_log(nome)}.")
        return {"ok": True}
    if caminho == "/api/usuario-criar":
        papel = str(d.get("papel", "leitura"))
        senha = d.get("senha", "")
        m = avaliar_nome(nome) or (avaliar_senha_usuario(senha, nome) if isinstance(senha, str) else "Senha inválida.") or ("" if papel in PAPEIS else "Tipo de conta inválido.")
        if m:
            return {"erro": m}
        with sen_lock:
            lista = ler_usuarios()
            if any(u["nome"].lower() == nome.lower() for u in lista):
                return {"erro": "Já existe um usuário com esse nome."}
            if len(lista) >= 50:
                return {"erro": "Limite de 50 usuários."}
            lista.append(novo_usuario(nome, senha, papel, adm, True))
            gravar_usuarios(lista)
        log("seguranca", f"{adm} criou o usuário {nome} ({PAPEIS[papel]}).")
        if papel == "admin":
            avisar(f"{adm} criou o administrador '{nome}' no painel da Sentinela.", "seguranca")
        return {"ok": True}
    with sen_lock:
        lista = ler_usuarios()
        alvo = next((u for u in lista if u["nome"].lower() == nome.lower()), None)
        if not alvo:
            return {"erro": "Usuário não encontrado."}
        ultimo_admin = alvo["papel"] == "admin" and sum(1 for u in lista if u["papel"] == "admin") <= 1
        if caminho == "/api/usuario-remover":
            if alvo["nome"].lower() == adm.lower():
                return {"erro": "Você não pode remover a si mesmo."}
            if ultimo_admin:
                return {"erro": "Não dá para remover o último administrador."}
            lista = [u for u in lista if u is not alvo]
            msg = f"{adm} removeu o usuário {alvo['nome']}."
        elif caminho == "/api/usuario-papel":
            papel = str(d.get("papel", ""))
            if papel not in PAPEIS:
                return {"erro": "Tipo de conta inválido."}
            if papel != "admin" and ultimo_admin:
                return {"erro": "Não dá para tirar o último administrador."}
            alvo["papel"] = papel
            msg = f"{adm} mudou {alvo['nome']} para {PAPEIS[papel]}."
        elif caminho == "/api/usuario-totp-zerar":
            alvo["totp"] = ""
            msg = f"{adm} desligou a verificação em dois passos de {alvo['nome']}."
        else:  # /api/usuario-senha
            if alvo["nome"].lower() == adm.lower():
                return {"erro": "Para trocar a sua senha, use 'Minha conta'."}
            senha = d.get("senha", "")
            m = avaliar_senha_usuario(senha, alvo["nome"]) if isinstance(senha, str) else "Senha inválida."
            if m:
                return {"erro": m}
            alvo.update({k: v for k, v in novo_usuario(alvo["nome"], senha, alvo["papel"], alvo["por"]).items() if k in ("sal", "it", "hash")}, trocar=True)
            msg = f"{adm} redefiniu a senha de {alvo['nome']} (ele terá de trocá-la no próximo acesso)."
        gravar_usuarios(lista)
    if caminho in ("/api/usuario-papel", "/api/usuario-totp-zerar"):
        ajustar_sessoes(alvo["nome"], papel=alvo["papel"])
    else:
        encerrar_sessoes(usuario=alvo["nome"])
    log("seguranca", msg)
    return {"ok": True}


def dados_admin():
    """Tudo que a página de administração mostra: contas, sessões abertas, bloqueios e o registro de acessos."""
    t = time.time()
    with sen_lock:
        ses = [{"usuario": v["usuario"], "papel": PAPEIS.get(v["papel"], ""), "desde": time.strftime("%d/%m %H:%M", time.localtime(v["ini"]))} for v in sessoes.values()]
        bl = [{"nome": k, "falhas": v["falhas"], "seg": int(v["ate"] - t)} for k, v in bloq_est["u"].items() if v["ate"] > t]
    with ev_lock:
        aud = [e for e in eventos if e["tipo"] == "seguranca" or e["texto"].startswith(("Entrada no painel", "Saída do painel"))][-120:][::-1]
    with ac_lock:
        acc = [dict(a, nome=TIPOS_ACESSO.get(a["tipo"], a["tipo"])) for a in acessos[-100:]][::-1]
    return {"acessos": acc, "aviso_login": bool(cfg.get("aviso_login", True)), "tg": bool(cfg.get("tg_token") and cfg.get("tg_chat")),
            "ocioso": cfg.get("ocioso_min", 0), "usuarios": usuarios_publico(), "sessoes": ses, "bloqueios": bl, "auditoria": aud, "recup": bool(ler_recup()),
            "papeis": PAPEIS, "regras": {"min": PAINEL_SENHA_MIN}}


def usuarios_publico():
    return [{"nome": u["nome"], "papel": u["papel"], "papel_nome": PAPEIS[u["papel"]], "criado": u["criado"], "ultimo": u["ultimo"], "trocar": u["trocar"], "por": u["por"], "totp": bool(u.get("totp"))}
            for u in ler_usuarios()]


class Servidor(ThreadingHTTPServer):
    """Servidor local com teto de conexões ao mesmo tempo: um programa mal-comportado não consegue esgotar o computador."""
    daemon_threads = True
    allow_reuse_address = os.name != "nt"   # no Windows, SO_REUSEADDR deixa outro programa abrir a MESMA porta e atender no nosso lugar
    _vagas = threading.BoundedSemaphore(48)

    def server_bind(self):
        if os.name == "nt" and hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)  # só nós ficamos com a porta
        super().server_bind()

    def process_request(self, request, client_address):
        if not self._vagas.acquire(blocking=False):
            self.shutdown_request(request)
            return
        super().process_request(request, client_address)

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._vagas.release()


class H(BaseHTTPRequestHandler):
    timeout = 10  # derruba conexões lentas ou paradas

    def log_message(self, *a):
        pass

    def host_ok(self):  # bloqueia ataques de outros sites (DNS rebinding)
        hs = self.headers.get_all("Host") or []  # exatamente um Host: dois cabeçalhos é tentativa de enganar a conferência
        return len(hs) == 1 and hs[0] in (f"127.0.0.1:{PORTA[0]}", f"localhost:{PORTA[0]}")

    def cookie_ok(self):
        for parte in self.headers.get("Cookie", "").split(";"):
            k, _, v = parte.strip().partition("=")
            if k == "sid" and secrets.compare_digest(v.encode(), SID.encode()):
                return True
        return False

    def cookie(self, nome):
        for parte in self.headers.get("Cookie", "").split(";"):
            k, _, v = parte.strip().partition("=")
            if k == nome:
                return v
        return ""

    def auth_ok(self, tocar=False):
        return sessao_valida(self.cookie("auth"), tocar)

    def sessao(self):
        return dados_sessao(self.cookie("auth"))

    def enviar(self, corpo, tipo, codigo=200, extra=(), nonce=None):
        self.send_response(codigo)
        self.send_header("Content-Type", tipo + "; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("Cross-Origin-Opener-Policy", "same-origin")
        self.send_header("Permissions-Policy", "camera=(), microphone=(), geolocation=(), payment=()")
        self.send_header("Content-Security-Policy",
                         "default-src 'none'; script-src " + (f"'nonce-{nonce}'" if nonce else "'none'") + "; style-src 'unsafe-inline'; img-src data:; "
                         "connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'; object-src 'none'")
        for k, v in extra:
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(corpo)

    def do_GET(self):
        if not self.host_ok():
            registrar_bloqueio("endereço de acesso inválido")
            return self.enviar(b"negado", "text/plain", 403)
        u = urlsplit(self.path)
        if u.path == "/api/id":
            self.enviar(b"painel-rede", "text/plain")
        elif u.path == "/api/versao":  # a cópia nova pergunta qual versão está aberta, para trocar a antiga
            self.enviar(json.dumps({"versao": VERSAO}).encode(), "application/json")
        elif u.path == "/api/vivo":  # a tela de entrada avisa que a janela está aberta
            if not self.cookie_ok():
                return self.enviar(b"negado", "text/plain", 403)
            ultimo[0], ultimo[1] = time.time(), True
            self.enviar(b"ok", "text/plain")
        elif u.path == "/api/estado":
            if not self.cookie_ok():
                return self.enviar(b"negado", "text/plain", 403)
            if not self.auth_ok():
                return self.enviar(b'{"erro":"login"}', "application/json", 401)
            ultimo[0], ultimo[1] = time.time(), True
            self.enviar(json.dumps({**estado(self.sessao()), "token": TOKEN}).encode(), "application/json")
        elif u.path in ("/admin", "/api/admin"):
            if not self.cookie_ok():
                return self.enviar(b"negado", "text/plain", 403)
            sess = self.sessao()
            if not sess:
                if u.path == "/api/admin":
                    return self.enviar(b'{"erro":"login"}', "application/json", 401)
                self.send_response(302); self.send_header("Location", "/"); self.end_headers(); return
            if sess["papel"] != "admin":
                return self.enviar("Só administradores abrem esta página.".encode(), "text/plain", 403)
            if sess.get("trocar"):
                self.send_response(302); self.send_header("Location", "/"); self.end_headers(); return
            ultimo[0], ultimo[1] = time.time(), True
            if u.path == "/api/admin":
                return self.enviar(json.dumps(dados_admin()).encode(), "application/json")
            nonce = secrets.token_urlsafe(12)
            self.enviar(ADMIN.replace("__TOKEN__", TOKEN).replace("__NONCE__", nonce).encode(), "text/html", 200, (), nonce)
        elif u.path in ("/", "/index.html"):
            k = parse_qs(u.query).get("k", [""])[0]
            chave_ok = secrets.compare_digest(k.encode(), KEY.encode())
            if k and not chave_ok:
                registrar_bloqueio("chave de abertura errada")
            if not (chave_ok or self.cookie_ok()):
                return self.enviar("Acesso negado. Abra a Sentinela pelo atalho.".encode(), "text/plain", 403)
            nonce = secrets.token_urlsafe(12)
            if self.auth_ok():
                pagina = PAGINA.replace("__TOKEN__", TOKEN).replace("__NONCE__", nonce)
            else:
                ultimo[0], ultimo[1] = time.time(), True
                pagina = LOGIN.replace("__MODO__", modo_acesso()).replace("__NONCE__", nonce)
            extra = [("Set-Cookie", f"sid={SID}; Path=/; HttpOnly; SameSite=Strict")] if chave_ok else []
            self.enviar(pagina.encode(), "text/html", 200, extra, nonce)
        else:
            self.enviar(b"nao encontrado", "text/plain", 404)

    def do_POST(self):
        origem = self.headers.get("Origin")
        caminho = urlsplit(self.path).path
        try:
            tam = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            tam = 99999
        if tam < 0:
            tam = 99999
        base_ok = (self.host_ok() and self.cookie_ok() and "Transfer-Encoding" not in self.headers
                   and self.headers.get("Content-Type", "").startswith("application/json")
                   and self.headers.get("Sec-Fetch-Site", "same-origin") in ("same-origin", "none")
                   and origem in (None, f"http://127.0.0.1:{PORTA[0]}", f"http://localhost:{PORTA[0]}"))
        publica = caminho in ("/api/login", "/api/painel-criar", "/api/recuperar", "/api/contas-importar-inicial")
        limite = 65536 if caminho in ("/api/contas-importar", "/api/contas-importar-inicial") else 4096
        token_ok = secrets.compare_digest(self.headers.get("X-Token", "").encode(), TOKEN.encode())
        if base_ok and tam <= limite and not publica and token_ok and not self.auth_ok(True):
            return self.enviar(b'{"erro":"login"}', "application/json", 401)  # sessão expirou: volta para a tela de entrada
        ok = base_ok and (publica or (token_ok and self.auth_ok()))
        if not ok or tam > limite:
            if self.cookie_ok() or not self.host_ok():  # janela antiga sem cookie válido não conta como ataque
                registrar_bloqueio("pedido de alteração recusado")
            return self.enviar(b'{"erro":"negado"}', "application/json", 403)
        sess = None if publica else self.sessao()
        if sess:  # conta que ainda precisa trocar a senha provisória, ou que só pode visualizar
            if sess.get("trocar") and caminho not in ("/api/sair", "/api/painel-trocar"):
                return self.enviar(b'{"erro":"trocar_senha"}', "application/json", 409)
            if sess["papel"] != "admin" and caminho not in SO_LEITURA_OK:
                return self.enviar(b'{"erro":"sem_permissao"}', "application/json", 409)
        extra = []
        try:
            d = json.loads(self.rfile.read(tam) or b"{}")
            if not isinstance(d, dict):
                raise ValueError
            if caminho == "/api/login":
                r, tok = entrar_painel(d.get("usuario", ""), d.get("senha", ""), d.get("codigo", ""))
                if tok:
                    extra = [("Set-Cookie", f"auth={tok}; Path=/; HttpOnly; SameSite=Strict")]
                return self.enviar(json.dumps(r).encode(), "application/json", 200 if tok else 401, extra)
            if caminho == "/api/painel-criar":
                r, tok = criar_primeiro_admin(d.get("usuario", ""), d.get("senha", ""), d.get("confirma", ""))
                if tok:
                    extra = [("Set-Cookie", f"auth={tok}; Path=/; HttpOnly; SameSite=Strict")]
                return self.enviar(json.dumps(r).encode(), "application/json", 200 if tok else 400, extra)
            if caminho == "/api/recuperar":
                r, tok = recuperar_acesso(d.get("chave", ""), d.get("usuario", ""), d.get("senha", ""), d.get("confirma", ""))
                if tok:
                    extra = [("Set-Cookie", f"auth={tok}; Path=/; HttpOnly; SameSite=Strict")]
                return self.enviar(json.dumps(r).encode(), "application/json", 200 if tok else 400, extra)
            if caminho == "/api/contas-importar-inicial":
                r = importar_contas(d.get("arquivo"), True)
                return self.enviar(json.dumps(r).encode(), "application/json", 200 if r.get("ok") else 400)
            if caminho == "/api/atividade":
                return self.enviar(json.dumps({"ok": tocar_sessao(self.cookie("auth"))}).encode(), "application/json")
            if caminho == "/api/sair":
                encerrar_sessoes_do_cookie = self.cookie("auth")
                with sen_lock:
                    sessoes.pop(encerrar_sessoes_do_cookie, None)
                log("sistema", "Saída do painel" + (f": {sess['usuario']}." if sess else "."))
                if sess:
                    registrar_acesso("saiu", sess["usuario"])
                return self.enviar(b'{"ok":true}', "application/json", 200,
                                   [("Set-Cookie", "auth=; Path=/; HttpOnly; SameSite=Strict; Max-Age=0")])
            if caminho == "/api/painel-trocar":
                r = trocar_senha_usuario(sess["usuario"], d.get("atual", ""), d.get("nova", ""), d.get("confirma", ""), self.cookie("auth")) if sess else {"erro": "login"}
            elif caminho in ROTAS_USU:
                r = gerir_usuarios(caminho, d, sess) if sess else {"erro": "login"}
            elif caminho in ROTAS_TOTP:
                r = gerir_totp(caminho, d, sess) if sess else {"erro": "login"}
            else:
                r = acao(caminho, d, sess["usuario"] if sess else None) or {}
        except (ValueError, KeyError, TypeError, AttributeError, OverflowError, IndexError, ZeroDivisionError, RecursionError):
            r = {"erro": "dados inválidos"}
        except OSError:
            r = {"erro": "Não consegui gravar no disco."}
        except Exception as e:  # nenhum erro inesperado deixa o painel sem resposta nem mostra detalhes por fora
            log("sistema", f"Erro interno em {caminho[:40]}: {type(e).__name__}.")
            r = {"erro": "Erro interno. Tente de novo."}
        self.enviar(json.dumps(r).encode(), "application/json")


LOGIN = r"""<!doctype html><html lang="pt-BR"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light dark"><title>Sentinela</title><link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 30 30'%3E%3Crect width='30' height='30' rx='8' fill='%2310a07c'/%3E%3Crect x='6' y='17' width='4' height='7' rx='1.5' fill='%23fff'/%3E%3Crect x='13' y='12' width='4' height='12' rx='1.5' fill='%23fff'/%3E%3Crect x='20' y='6' width='4' height='18' rx='1.5' fill='%23fff'/%3E%3C/svg%3E">
<style>
:root{--bg:#edf3f1;--panel:#fff;--soft:#f3f7f6;--ink:#0f2a2e;--mut:#5b7176;--line:#d6e2df;--ac:#10a07c;--bad:#d64545;--btn:#0d3740;--btnink:#fff}
@media(prefers-color-scheme:dark){:root{--bg:#0a181b;--panel:#10252a;--soft:#0d1f23;--ink:#e3efed;--mut:#8ca9a9;--line:#1e3a3f;--ac:#2fd3a7;--bad:#ff6b6b;--btn:#2fd3a7;--btnink:#06221d}}
*{box-sizing:border-box;margin:0}
body{background:var(--bg);color:var(--ink);font:15px/1.5 "Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;min-height:100vh;display:grid;place-items:center;padding:16px}
main{background:var(--panel);border:1px solid var(--line);border-radius:16px;padding:32px;width:min(420px,100%);display:grid;gap:14px}
.logo{display:flex;align-items:center;gap:10px;font:650 20px "Segoe UI Variable Display","Segoe UI",sans-serif}
.logo svg{width:28px;height:28px;stroke:var(--ac);fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
h1{font-size:18px;font-weight:600}.mut{color:var(--mut);font-size:13.5px}
form{display:grid;gap:10px}
label{display:grid;gap:4px;font-size:13.5px;color:var(--mut)}
input[type=password],input[type=text]{font:inherit;color:var(--ink);padding:10px 12px;border:1px solid var(--line);border-radius:10px;background:var(--soft);width:100%}
input:focus-visible,button:focus-visible{outline:2px solid var(--ac);outline-offset:1px}
.chk{display:flex;align-items:center;gap:8px;flex-direction:row;font-size:13.5px}
button.p{font:inherit;font-weight:600;cursor:pointer;border:0;border-radius:10px;padding:11px 14px;background:var(--btn);color:var(--btnink)}
button.p:disabled{opacity:.55;cursor:not-allowed}
#msg{color:var(--bad);min-height:1.4em;font-size:14px}
details{font-size:13.5px;color:var(--mut)}summary{cursor:pointer}
[hidden]{display:none!important}
</style></head><body><main>
<div class="logo"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3l8 3v6c0 5-3.5 8-8 9-4.5-1-8-4-8-9V6z"/><path d="M9 12l2 2 4-4"/></svg>Sentinela</div>
<h1 id="tit"></h1><p class="mut" id="sub"></p>
<form id="f" autocomplete="on">
<label>Usuário<input id="usu" type="text" maxlength="32" autocomplete="username" required autofocus></label>
<label id="lc" hidden>Chave de recuperação<input id="chv" type="text" maxlength="40" autocomplete="off" placeholder="XXXXX-XXXXX-XXXXX-XXXXX-XXXXX"></label>
<label id="ls">Senha<input id="sen" type="password" maxlength="128" required></label>
<label id="l2" hidden>Repita a senha<input id="sen2" type="password" maxlength="128" autocomplete="new-password"></label>
<label id="lcod" hidden>Código do aplicativo autenticador<input id="cod" type="text" inputmode="numeric" maxlength="7" autocomplete="one-time-code" placeholder="6 dígitos"></label>
<label class="chk"><input type="checkbox" id="ver">Mostrar a senha</label>
<div id="msg" role="alert"></div>
<button class="p" id="ent" type="submit"></button>
</form>
<details id="imp" hidden><summary>Já tenho o arquivo de contas de outro computador</summary><p style="margin-top:8px">Na Sentinela de origem, entre como administrador, abra Administração e clique em "Baixar arquivo de contas". Escolha o arquivo aqui: as mesmas contas passam a existir neste computador, com as mesmas senhas.</p><input type="file" id="arqC" accept=".sentinela,.json,application/json" style="margin-top:8px"></details>
<details id="mig"><summary>Atualizou a Sentinela?</summary><p style="margin-top:8px">Se antes você entrava só com uma senha, o seu usuário agora é <b>admin</b>, com a mesma senha de antes. Depois de entrar, abra Administração para criar as contas de cada pessoa e gerar a chave de recuperação.</p></details>
<details id="esq"><summary>Esqueci a senha</summary><p style="margin-top:8px">Quem tem a <b>chave de recuperação</b> (mostrada ao administrador quando a conta foi criada) pode redefinir a senha. Sem a chave, peça a um administrador para redefinir a sua senha.</p><button class="p" id="goRec" type="button" style="margin-top:8px;width:100%">Usar a chave de recuperação</button></details>
<div id="cv" hidden>
<p style="margin:6px 0">Esta é a sua <b>chave de recuperação</b>. Ela aparece <b>só esta vez</b>. Anote em papel e guarde em lugar seguro: é o único jeito de recuperar o acesso de administrador se a senha for esquecida.</p>
<div id="chave" style="font:600 18px Consolas,monospace;letter-spacing:1px;padding:12px;border:1px dashed var(--line);border-radius:10px;text-align:center;background:var(--soft);user-select:all;word-break:break-all"></div>
<label class="chk" style="margin:10px 0"><input type="checkbox" id="cvOk">Anotei e guardei a chave</label>
<button class="p" id="cvGo" type="button" disabled style="width:100%">Continuar</button>
</div>
</main><script nonce="__NONCE__">try{if(location.search)history.replaceState(null,'',location.pathname)}catch(e){}

const modo0='__MODO__',$=s=>document.querySelector(s),ent=$('#ent');
let modo=modo0;
function tela(){const c=modo==='criar',r=modo==='recuperar',b=modo0==='bloqueado';
$('#tit').textContent=c?'Crie o administrador do painel':r?'Recuperar o acesso':'Entrar no painel';
$('#sub').textContent=c?'Cada pessoa vai ter o próprio usuário e senha. Comece criando o administrador, que depois cadastra os outros. Senha com pelo menos 8 caracteres; uma frase longa é mais segura.':r?(b?'O arquivo de usuários desta instalação não foi encontrado. Digite a chave de recuperação e crie de novo o administrador.':'Digite a chave de recuperação, o usuário e uma senha nova.'):'Digite o seu usuário e a sua senha.';
ent.textContent=c?'Criar administrador e entrar':r?'Redefinir a senha e entrar':'Entrar';
$('#l2').hidden=!(c||r);$('#sen2').required=c||r;$('#lc').hidden=!r;$('#chv').required=r;
$('#sen').autocomplete=(c||r)?'new-password':'current-password';$('#usu').autocomplete=c?'off':'username';
$('#esq').hidden=c||r;$('#mig').hidden=c||r;$('#imp').hidden=!c;if(b&&modo==='login'){modo='recuperar';tela();return}
$('#ls').firstChild.textContent=(c||r)?'Senha nova':'Senha';if(c)$('#ls').firstChild.textContent='Senha'}
tela();
$('#arqC').onchange=async e=>{const f=e.target.files[0];if(!f)return;if(f.size>60000){erro('Arquivo grande demais para ser um arquivo de contas.');return}
let o;try{o=JSON.parse(await f.text())}catch(x){erro('Este arquivo não é válido.');return}
try{const r=await fetch('/api/contas-importar-inicial',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({arquivo:o})});const j=await r.json();
if(j.ok){erro('');location.reload()}else erro(j.erro||'Não consegui importar.')}catch(x){erro('A Sentinela não respondeu.')}};
$('#goRec').onclick=()=>{modo='recuperar';erro('');tela()};
const erro=t=>{$('#msg').textContent=t};
$('#ver').onchange=e=>{$('#sen').type=$('#sen2').type=e.target.checked?'text':'password'};
let tmr;
function esperar(n){clearInterval(tmr);ent.disabled=true;const fim=Date.now()+n*1000;const f=()=>{const q=Math.ceil((fim-Date.now())/1000);if(q<=0){clearInterval(tmr);ent.disabled=false;erro('');return}erro('Muitas tentativas. Aguarde '+q+' s.')};f();tmr=setInterval(f,500)}
$('#f').onsubmit=async e=>{e.preventDefault();const senha=$('#sen').value;
if((modo==='criar'||modo==='recuperar')&&senha!==$('#sen2').value){erro('As duas senhas não são iguais.');return}
ent.disabled=true;erro('');let espera=0,pedeCod=false;
const url=modo==='criar'?'/api/painel-criar':modo==='recuperar'?'/api/recuperar':'/api/login';
try{const r=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({usuario:$('#usu').value,senha:senha,confirma:$('#sen2').value,chave:$('#chv').value,codigo:$('#cod').value})});
const j=await r.json();
if(j.ok&&j.chave){$('#f').hidden=true;$('#esq').hidden=true;$('#tit').textContent='Guarde a chave de recuperação';$('#sub').textContent='';$('#chave').textContent=j.chave;$('#cv').hidden=false;return}
if(j.ok){location.reload();return}
if(j.codigo){pedeCod=true;$('#lcod').hidden=false;$('#cod').focus()}
erro(j.erro||'Não foi possível entrar.');espera=j.espera||0}
catch(x){erro('A Sentinela não respondeu. Feche esta janela e abra pelo atalho.')}
if(!pedeCod){$('#sen').value='';$('#sen2').value=''}if(espera)esperar(espera);else ent.disabled=false;(pedeCod?$('#cod'):$('#sen')).focus()};
$('#cvOk').onchange=e=>{$('#cvGo').disabled=!e.target.checked};$('#cvGo').onclick=()=>location.reload();
const vivo=()=>fetch('/api/vivo').catch(()=>{});vivo();setInterval(vivo,30000);
</script></body></html>
"""

ADMIN = r"""<!doctype html><html lang="pt-BR"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light dark"><title>Sentinela · Administração</title><link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 30 30'%3E%3Crect width='30' height='30' rx='8' fill='%2310a07c'/%3E%3Crect x='6' y='17' width='4' height='7' rx='1.5' fill='%23fff'/%3E%3Crect x='13' y='12' width='4' height='12' rx='1.5' fill='%23fff'/%3E%3Crect x='20' y='6' width='4' height='18' rx='1.5' fill='%23fff'/%3E%3C/svg%3E">
<style>
:root{--bg:#edf3f1;--panel:#fff;--soft:#f3f7f6;--ink:#0f2a2e;--mut:#5b7176;--line:#d6e2df;--ac:#10a07c;--bad:#d64545;--warn:#b57e00;--btn:#0d3740;--btnink:#fff;--sec:#e2ecea}
@media(prefers-color-scheme:dark){:root{--bg:#0a181b;--panel:#10252a;--soft:#0d1f23;--ink:#e3efed;--mut:#8ca9a9;--line:#1e3a3f;--ac:#2fd3a7;--bad:#ff6b6b;--warn:#f0b72f;--btn:#2fd3a7;--btnink:#06221d;--sec:#193338}}
*{box-sizing:border-box;margin:0}
body{background:var(--bg);color:var(--ink);font:15px/1.5 "Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;padding:20px}
.w{max-width:1000px;margin:0 auto;display:grid;gap:16px}
header{display:flex;align-items:center;gap:12px;flex-wrap:wrap}header h1{font-size:22px;flex:1}
.mut{color:var(--mut);font-size:13.5px}
section{background:var(--panel);border:1px solid var(--line);border-radius:14px;padding:18px;display:grid;gap:12px}
h2{font-size:17px}
table{width:100%;border-collapse:collapse;font-size:14px}th,td{text-align:left;padding:8px 6px;border-bottom:1px solid var(--line);vertical-align:middle}th{color:var(--mut);font-weight:600;font-size:12.5px}
input,select{font:inherit;color:var(--ink);padding:9px 11px;border:1px solid var(--line);border-radius:9px;background:var(--soft)}
input:focus-visible,select:focus-visible,button:focus-visible,a:focus-visible{outline:2px solid var(--ac);outline-offset:1px}
button,a.b{font:inherit;font-weight:600;cursor:pointer;border:0;border-radius:9px;padding:8px 12px;background:var(--btn);color:var(--btnink);text-decoration:none;display:inline-block}
button.s,a.b.s{background:var(--sec);color:var(--ink)}button.r{background:var(--bad);color:#fff}
.row{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.tag{font-size:12px;padding:2px 8px;border-radius:99px;background:var(--sec)}.tag.w2{background:var(--warn);color:#fff}
#msg{min-height:1.4em;font-size:14px}#msg.e{color:var(--bad)}#msg.o{color:var(--ac)}
#chaveBox{display:none;border:1px dashed var(--line);border-radius:10px;padding:12px;background:var(--soft)}
#chaveBox b{font:600 18px Consolas,monospace;letter-spacing:1px;user-select:all;word-break:break-all}
.cx{max-height:340px;overflow:auto}
[hidden]{display:none!important}
</style></head><body><div class="w">
<header><h1>Administração da Sentinela</h1><span class="mut" id="eu"></span><a class="b s" href="/">Voltar ao painel</a></header>
<section><h2>Confirme que é você</h2>
<p class="mut">Toda alteração abaixo pede a sua senha de administrador, para que ninguém use uma janela deixada aberta para mexer nas contas.</p>
<div class="row"><input id="adm" type="password" maxlength="128" autocomplete="current-password" placeholder="Sua senha" aria-label="Sua senha de administrador" style="min-width:260px"></div>
<div id="msg" role="status" aria-live="polite"></div>
<div id="chaveBox"><p class="mut" style="margin-bottom:6px">Nova chave de recuperação (aparece só agora; a anterior deixou de valer). Anote em papel e guarde em lugar seguro:</p><b id="chaveTxt"></b></div></section>
<section><h2>Usuários</h2><div class="cx"><table><thead><tr><th>Usuário</th><th>Tipo</th><th>Último acesso</th><th>Situação</th><th>Ações</th></tr></thead><tbody id="us"></tbody></table></div>
<h2 style="margin-top:6px">Novo usuário</h2>
<div class="row"><input id="nNome" maxlength="32" placeholder="Usuário (ex.: nome.sobrenome)" aria-label="Novo usuário" autocomplete="off">
<input id="nSen" type="text" maxlength="128" placeholder="Senha provisória" aria-label="Senha provisória" autocomplete="off">
<select id="nPapel" aria-label="Tipo de conta"><option value="leitura">Só visualizar</option><option value="admin">Administrador</option></select>
<button id="nGer" class="s" type="button">Gerar senha</button><button id="nCri" type="button">Criar usuário</button></div>
<p class="mut">A pessoa precisa trocar a senha provisória no primeiro acesso. “Só visualizar” vê o painel, mas não muda nada. Só administradores abrem esta página.</p></section>
<section><h2>Copiar contas para outro computador</h2>
<p class="mut">Cada computador tem as suas próprias contas. Para ter as mesmas em outro computador, baixe o arquivo aqui e importe lá (na tela de entrada de uma Sentinela nova, ou aqui mesmo em outra já usada). A senha de cada pessoa vai embaralhada: ninguém consegue ler. A verificação em dois passos não é copiada, cada um liga de novo. Mudanças feitas depois não se copiam sozinhas: baixe de novo. Apague o arquivo depois de usar e não o envie por e-mail ou mensagem.</p>
<div class="row"><button id="ctExp" type="button">Baixar arquivo de contas</button><button id="ctImpBt" class="s" type="button">Importar arquivo de contas</button><input id="ctImp" type="file" accept=".sentinela,.json,application/json" hidden></div></section>
<section><h2>Quem está usando</h2>
<p class="mut">Toda entrada, saída e senha errada fica anotada aqui, com o computador onde aconteceu. Cada computador tem o seu registro; para ver de qualquer lugar, ligue o aviso pelo Telegram: cada entrada chega no seu celular.</p>
<label class="chk"><input type="checkbox" id="avL"> Avisar pelo Telegram a cada entrada, saída e senha errada</label><p class="mut" id="avLt"></p>
<div class="cx"><table><thead><tr><th>Quando</th><th>Quem</th><th>O que</th><th>Computador</th></tr></thead><tbody id="ac"></tbody></table></div></section>
<section><h2>Saída automática por inatividade</h2>
<p class="mut">Hoje fica desligada: o painel só bloqueia quando a pessoa sai. Se ligar, quem ficar parado pelo tempo escolhido precisa entrar de novo. 0 = desligada.</p>
<div class="row"><input id="oc" type="number" min="0" max="480" style="width:110px" aria-label="Minutos de inatividade"><span class="mut">minutos</span><button id="ocSalvar" class="s" type="button">Salvar</button></div></section>
<section><h2>Sessões abertas agora</h2><div class="cx"><table><thead><tr><th>Usuário</th><th>Tipo</th><th>Desde</th><th></th></tr></thead><tbody id="se"></tbody></table></div>
<div id="bl"></div></section>
<section><h2>Chave de recuperação</h2><p class="mut" id="rc"></p><div class="row"><button id="rcNova" class="s" type="button">Gerar nova chave</button></div></section>
<section><h2>Registro de acessos e alterações</h2><div class="cx"><table><tbody id="au"></tbody></table></div></section>
</div><script nonce="__NONCE__">
let TK='__TOKEN__';const $=s=>document.querySelector(s);
const el=(t,c,x)=>{const e=document.createElement(t);if(c)e.className=c;if(x!=null)e.textContent=x;return e};
const msg=(t,ok)=>{const m=$('#msg');m.textContent=t;m.className=ok?'o':'e'};
async function post(u,o){const r=await fetch(u,{method:'POST',headers:{'X-Token':TK,'Content-Type':'application/json'},body:JSON.stringify(o)});
if(r.status===401){location.href='/';return {erro:'Sessão encerrada.'}}if(r.status===409){location.href='/';return {erro:'Sem permissão.'}}
try{return await r.json()}catch(x){return {erro:'Resposta inválida.'}}}
async function agir(u,o,ok){if(!$('#adm').value){msg('Digite a sua senha no campo acima.');$('#adm').focus();return null}
const r=await post(u,{...o,senha_admin:$('#adm').value});if(r.ok){msg(ok||'Feito.',1);await carregar()}else msg(r.erro||'Não foi possível.');return r}
function gerar(){const a='abcdefghjkmnpqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ23456789';const b=new Uint32Array(14);crypto.getRandomValues(b);let t='';for(const x of b)t+=a[x%a.length];return t.slice(0,4)+'-'+t.slice(4,9)+'-'+t.slice(9)+'7'}
$('#nGer').onclick=()=>{$('#nSen').value=gerar()};
$('#nCri').onclick=async()=>{const r=await agir('/api/usuario-criar',{nome:$('#nNome').value,senha:$('#nSen').value,papel:$('#nPapel').value},'Usuário criado. Passe o usuário e a senha provisória a ele, pessoalmente.');if(r&&r.ok){$('#nNome').value='';$('#nSen').value=''}};
$('#ctExp').onclick=async()=>{const r=await agir('/api/contas-exportar',{},'Arquivo gerado. Guarde em lugar seguro e apague depois de importar.');
if(r&&r.arquivo){const b=new Blob([JSON.stringify(r.arquivo,null,1)],{type:'application/json'}),a=document.createElement('a');a.href=URL.createObjectURL(b);a.download='Contas Sentinela '+new Date().toISOString().slice(0,10)+'.sentinela';document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000)}};
$('#ctImpBt').onclick=()=>{if(!$('#adm').value){msg('Digite a sua senha no campo acima.');$('#adm').focus();return}$('#ctImp').click()};
$('#ctImp').onchange=async e=>{const f=e.target.files[0];e.target.value='';if(!f)return;if(f.size>60000){msg('Arquivo grande demais para ser um arquivo de contas.');return}
let o;try{o=JSON.parse(await f.text())}catch(x){msg('Este arquivo não é válido.');return}
const r=await post('/api/contas-importar',{arquivo:o,senha_admin:$('#adm').value});if(r.ok){msg(r.novos+' conta(s) nova(s) importada(s)'+(r.ja_existiam?' ('+r.ja_existiam+' já existia(m) aqui e não foi(ram) alterada(s))':'')+'.',1);await carregar()}else msg(r.erro||'Não consegui importar.')};
$('#avL').onchange=()=>agir('/api/aviso-login',{on:$('#avL').checked},'Salvo.').then(r=>{if(!r||!r.ok)carregar()});
$('#ocSalvar').onclick=()=>agir('/api/ocioso',{minutos:parseInt($('#oc').value||'0',10)},'Salvo.');
$('#rcNova').onclick=async()=>{const r=await agir('/api/recuperacao-nova',{},'Nova chave gerada.');if(r&&r.chave){$('#chaveTxt').textContent=r.chave;$('#chaveBox').style.display='block'}};
function btn(t,c,f){const b=el('button',c,t);b.type='button';b.onclick=f;return b}
function pintar(D){
if(document.activeElement!==$('#oc'))$('#oc').value=D.ocioso||0;OC=D.ocioso||0;
$('#rc').textContent=D.recup?'Existe uma chave de recuperação. Gerar outra invalida a atual.':'Ainda não existe chave de recuperação. Gere uma e guarde em lugar seguro.';
const us=$('#us');us.replaceChildren();
for(const u of D.usuarios){const tr=el('tr');tr.append(el('td','',u.nome),el('td','',u.papel_nome),el('td','',u.ultimo||'nunca entrou'));
const st=el('td');if(u.trocar)st.append(el('span','tag w2','senha provisória'));else st.append(el('span','tag','ativo'));if(u.totp)st.append(' ',el('span','tag','2FA'));tr.append(st);
const ac=el('td');const row=el('div','row');
const sel=el('select');for(const k in D.papeis){const o=el('option','',D.papeis[k]);o.value=k;if(k===u.papel)o.selected=true;sel.append(o)}
sel.setAttribute('aria-label','Tipo de '+u.nome);sel.onchange=()=>agir('/api/usuario-papel',{nome:u.nome,papel:sel.value},'Tipo alterado.').then(r=>{if(!r||!r.ok)carregar()});
row.append(sel,btn('Redefinir senha','s',()=>{const nv=gerar();$('#nSen').value=nv;agir('/api/usuario-senha',{nome:u.nome,senha:nv},'Senha redefinida para: '+nv+'  (passe a ele; precisará trocá-la ao entrar).')}),...(u.totp?[btn('Zerar 2FA','s',()=>agir('/api/usuario-totp-zerar',{nome:u.nome},'Verificação em dois passos desligada para '+u.nome+'.'))]:[]),btn('Remover','r',()=>{if(confirm('Remover o usuário '+u.nome+'?'))agir('/api/usuario-remover',{nome:u.nome},'Usuário removido.')}));
ac.append(row);tr.append(ac);us.append(tr)}
const se=$('#se');se.replaceChildren();
for(const x of D.sessoes){const tr=el('tr');tr.append(el('td','',x.usuario),el('td','',x.papel),el('td','',x.desde));const t=el('td');
if(x.usuario.toLowerCase()!==EU.toLowerCase())t.append(btn('Encerrar','s',()=>agir('/api/sessoes-encerrar',{nome:x.usuario},'Sessões encerradas.')));else t.append(el('span','mut','você'));tr.append(t);se.append(tr)}
const bl=$('#bl');bl.replaceChildren();
for(const b of D.bloqueios){const r=el('div','row');r.append(el('span','tag w2','bloqueado'),el('span','',b.nome+': '+b.falhas+' erros seguidos, espera de '+b.seg+' s'),btn('Liberar','s',()=>agir('/api/bloqueio-liberar',{nome:b.nome},'Bloqueio liberado.')));bl.append(r)}
const ac=$('#ac');ac.replaceChildren();for(const a of D.acessos){const tr=el('tr');tr.append(el('td','mut',a.quando.slice(5,16)),el('td','',a.usuario),el('td','',a.nome),el('td','mut',a.pc));ac.append(tr)}
if(!D.acessos.length){const tr=el('tr');tr.append(el('td','mut','Nenhum acesso registrado ainda.'));ac.append(tr)}
$('#avL').checked=!!D.aviso_login;$('#avLt').textContent=D.tg?'Telegram configurado neste computador.':'O Telegram ainda não está configurado neste computador (Configurações → Alertas). Sem ele, o aviso não é enviado.';
const au=$('#au');au.replaceChildren();
for(const e of D.auditoria){const tr=el('tr');tr.append(el('td','mut',e.quando),el('td','',e.texto));au.append(tr)}
if(!D.auditoria.length){const tr=el('tr');tr.append(el('td','mut','Nenhum registro ainda.'));au.append(tr)}}
let EU='',OC=0,atv=0,ultAtv=0;['mousemove','keydown','click','touchstart'].forEach(ev=>addEventListener(ev,()=>{atv=Date.now()},{passive:true}));
setInterval(()=>{if(OC&&atv>ultAtv){ultAtv=atv;post('/api/atividade',{})}},30000);
async function carregar(){const r=await fetch('/api/admin');if(r.status===401||r.status===403){location.href='/';return}pintar(await r.json())}
fetch('/api/estado').then(r=>r.json()).then(j=>{if(j.token)TK=j.token;EU=j.eu?j.eu.usuario:'';$('#eu').textContent='Entrou como '+EU;return carregar()}).catch(()=>location.href='/');
setInterval(()=>{if(!document.hidden)carregar().catch(()=>{})},15000);
fetch('/api/vivo').catch(()=>{});setInterval(()=>fetch('/api/vivo').catch(()=>{}),30000);
</script></body></html>
"""

PAGINA = r"""<!doctype html><html lang="pt-BR" data-t="dark"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light dark"><title>Sentinela</title><link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 30 30'%3E%3Crect width='30' height='30' rx='8' fill='%2310a07c'/%3E%3Crect x='6' y='17' width='4' height='7' rx='1.5' fill='%23fff'/%3E%3Crect x='13' y='12' width='4' height='12' rx='1.5' fill='%23fff'/%3E%3Crect x='20' y='6' width='4' height='18' rx='1.5' fill='%23fff'/%3E%3C/svg%3E">
<style>
:root{color-scheme:light;--bg:#edf3f1;--panel:#fff;--soft:#f3f7f6;--ink:#0f2a2e;--mut:#5b7176;--line:#d6e2df;--side:#0d3740;--sideink:#b7d1cd;--ac:#10a07c;--acs:rgba(16,160,124,.18);--warn:#d99a00;--bad:#d64545;--info:#2b6fd9;--btn:#0d3740;--btnink:#fff;--sec:#e2ecea}
html[data-t=dark]{color-scheme:dark;--bg:#0a181b;--panel:#10252a;--soft:#0d1f23;--ink:#e3efed;--mut:#8ca9a9;--line:#1e3a3f;--side:#06141a;--sideink:#8fb3b0;--ac:#2fd3a7;--acs:rgba(47,211,167,.2);--warn:#f0b72f;--bad:#ff6b6b;--info:#6ea8ff;--btn:#2fd3a7;--btnink:#06221d;--sec:#193338}
*{box-sizing:border-box;margin:0}
body{background:var(--bg);color:var(--ink);font:15px/1.5 "Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;display:grid;grid-template-columns:240px 1fr;min-height:100vh;font-variant-numeric:tabular-nums}
aside{background:var(--side);color:var(--sideink);padding:22px 14px 16px;overflow-y:auto;display:flex;flex-direction:column;gap:4px;position:sticky;top:0;height:100vh}
.logo{display:flex;align-items:center;gap:10px;color:#fff;font:650 18px "Segoe UI Variable Display","Segoe UI",sans-serif;margin:0 8px 24px}
nav{display:flex;flex-direction:column;gap:2px;flex:0 1 auto;min-height:60px;overflow-y:auto}
.cfm{display:flex;align-items:center;cursor:pointer;flex:none}.cfm input{width:20px;height:20px;cursor:pointer;accent-color:var(--ac)}
.ir{all:unset;box-sizing:border-box;cursor:pointer;display:flex;align-items:center;gap:8px;margin:0 2px 10px;padding:7px 10px;border-radius:10px;background:rgba(255,255,255,.08);font-size:13px;color:var(--sideink)}
.ir svg{width:15px;height:15px;stroke:currentColor;fill:none;stroke-width:2;stroke-linecap:round}.ir span{flex:1}.ir kbd{font-size:11px;opacity:.6;border:1px solid rgba(255,255,255,.25);border-radius:5px;padding:0 5px}
.ir:hover{background:rgba(255,255,255,.14);color:#fff}.ir:focus-visible{outline:2px solid #fff}
#ir{position:fixed;inset:0;z-index:98;background:rgba(0,0,0,.5);display:grid;align-items:start;justify-items:center;padding:12vh 16px}
#ir .cx{width:min(560px,100%);background:var(--panel);border:1px solid var(--line);border-radius:16px;box-shadow:0 20px 60px rgba(0,0,0,.4);overflow:hidden}
#ir input{width:100%;border:0;border-bottom:1px solid var(--line);border-radius:0;padding:16px 18px;font-size:16px;background:transparent}
#ir ul{list-style:none;padding:6px;max-height:50vh;overflow:auto}#ir li{display:flex;gap:10px;align-items:center;padding:9px 12px;border-radius:9px;cursor:pointer}
#ir li[aria-selected=true]{background:var(--sec)}#ir li small{color:var(--mut);margin-left:auto;font-size:12px}
.ft-tab td.b{width:38%}.ft-bar{height:8px;border-radius:99px;background:var(--sec);overflow:hidden}.ft-bar i{display:block;height:100%;background:var(--ac)}
.ft-ok{color:var(--ac)}.ft-atencao{color:var(--warn)}.ft-ruim{color:var(--bad)}
body.leitura nav button[data-a=ferramentas],body.leitura .ir{display:none}
nav .gn{font-size:10.5px;letter-spacing:.08em;text-transform:uppercase;opacity:.55;padding:12px 12px 3px}nav .gn:first-child{padding-top:2px}
nav button{all:unset;box-sizing:border-box;cursor:pointer;display:flex;align-items:center;gap:11px;padding:10px 12px;border-radius:10px}
nav button svg{flex:none;width:19px;height:19px;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
nav button span:first-of-type{flex:1}
nav button:hover{background:rgba(255,255,255,.07)}
nav button[aria-current=true]{background:rgba(255,255,255,.14);color:#fff}
nav button:focus-visible,.seg button:focus-visible{outline:2px solid #fff;outline-offset:1px}
.badge{background:var(--bad);color:#fff;border-radius:99px;font-size:12px;padding:0 8px;line-height:20px}
.foot{margin-top:auto;flex:none;display:grid;gap:12px;padding:0 4px}
.pill{display:flex;align-items:center;gap:9px;font-size:13px;color:#d6e8e5}
.pill i{width:10px;height:10px;border-radius:50%;background:#7d9996}
.seg{display:grid;grid-template-columns:repeat(3,1fr);background:rgba(255,255,255,.08);border-radius:9px;padding:3px}
.seg button{all:unset;cursor:pointer;text-align:center;font-size:12.5px;padding:5px 0;border-radius:7px}
.seg button[aria-pressed=true]{background:rgba(255,255,255,.2);color:#fff}
main{padding:30px 34px 60px;max-width:1140px;width:100%}
.hero{background:var(--panel);border:1px solid var(--line);border-radius:18px;padding:26px 28px 22px}
h1{font:650 38px/1.12 "Segoe UI Variable Display","Segoe UI",sans-serif;letter-spacing:-.02em}
.lvl{display:inline-block;width:14px;height:14px;border-radius:50%;margin-right:12px;vertical-align:middle;background:var(--mut)}
.sub{color:var(--mut);margin:8px 0 16px;max-width:64ch;min-height:1.5em}
canvas{display:block;width:100%}
.trace{height:210px}
.axis{display:flex;justify-content:space-between;color:var(--mut);font-size:12.5px;margin-top:2px}
.stats{display:flex;gap:38px;margin-top:14px;flex-wrap:wrap}
.stats b{display:block;font-size:25px;font-weight:650;line-height:1.2}.stats span{color:var(--mut);font-size:13px}
h2{font:650 17px "Segoe UI Variable Display","Segoe UI",sans-serif;margin:30px 0 12px}
h3{font-size:15px;margin:20px 0 4px}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));gap:14px}
.hi{display:grid;grid-template-columns:auto 1fr;gap:2px 10px;padding:10px 0;border-bottom:1px solid var(--line)}.hi:last-child{border:0}.hi i{width:10px;height:10px;border-radius:50%;margin-top:7px;background:var(--mut)}.hi.ruim i{background:var(--bad)}.hi.aviso i{background:var(--warn)}.hi.ok i{background:var(--ac)}.hi .t{font-weight:600}.hi .q{color:var(--mut);font-size:12.5px;font-weight:400;margin-right:8px}.hi .w{grid-column:2;color:var(--mut);font-size:13.5px;max-width:78ch}
.guia{max-width:80ch;margin-top:10px;padding:12px;border:1px dashed var(--line);border-radius:10px}.guia ol{margin:6px 0 8px 18px}.guia li{margin:3px 0}
.emg{display:grid;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));gap:12px;margin-top:10px}.emc .st{display:flex;align-items:center;gap:8px;font-weight:600}.emc .st i{width:10px;height:10px;border-radius:50%;background:var(--mut)}.emc.ok .st i{background:var(--ac)}.emc.lento .st i{background:var(--warn)}.emc.fora{border-color:var(--bad)}.emc.fora .st i{background:var(--bad)}.emc .por{color:var(--mut);font-size:13px;margin-top:6px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.row{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.spread{display:flex;justify-content:space-between;align-items:baseline;gap:8px}
.n{font-weight:600}.v{font-size:29px;font-weight:650;line-height:1.2;margin:2px 0 8px}
.mut{color:var(--mut);font-size:13px}
.strip{height:22px;margin:2px 0 8px}
.pc{display:flex;align-items:center;gap:14px;background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 18px}
.pc .info{flex:1;min-width:0}
.bars{display:flex;align-items:flex-end;gap:3px;height:22px}.bars i{width:5px;border-radius:2px;background:var(--line)}.bars i.on{background:var(--ac)}
.av{flex:none;width:40px;height:40px;border-radius:50%;display:grid;place-items:center;color:#fff}
.pc .av{background:var(--btn);color:var(--btnink)}
.av svg{width:21px;height:21px;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
.dev{display:flex;flex-direction:column;gap:8px}.dev.novo{border-color:var(--bad);box-shadow:0 0 0 1px var(--bad)}
.det:not([hidden]){display:flex;flex-direction:column;gap:8px}
.apt button{padding:8px 18px;font-weight:600}
#lista.rs{display:flex;flex-direction:column;gap:6px}
.rsr{display:grid;grid-template-columns:30px 40px minmax(150px,1.5fr) 130px minmax(110px,1fr) minmax(130px,auto);align-items:center;gap:8px 12px;padding:8px 14px;cursor:pointer}
.rsr:hover,.rsr:focus-visible{outline:2px solid var(--ac)}
.rsr .av{width:32px;height:32px}.rsr .rn{font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.rsr .rx{display:flex;gap:6px;flex-wrap:wrap;align-items:center}
.rsr.foco,.dev.foco{outline:2px solid var(--ac)}
@media(max-width:900px){.rsr{grid-template-columns:30px 40px 1fr}.rsr>*:nth-child(n+4){grid-column:3}}
.oc{margin-bottom:10px;display:flex;flex-direction:column;gap:6px}.oc summary{cursor:pointer;color:var(--ac);font-size:13px}
.vmodo{display:inline-flex;gap:4px}.vmodo button[aria-pressed=true]{background:var(--ac);color:#fff}
#lista.lm{display:flex;flex-direction:column;gap:8px}
#lista.lm .dev{display:grid;grid-template-columns:minmax(190px,1.2fr) minmax(0,2fr) minmax(250px,1fr) 80px 140px;align-items:center;gap:6px 14px;padding:10px 14px}
#lista.lm .dev>select{grid-column:1/-1;justify-self:start}
#lista.lm .dev .det{grid-column:1/-1;border-top:1px solid var(--bd,rgba(128,128,128,.25));padding-top:8px}
@media(max-width:900px){#lista.lm .dev{grid-template-columns:1fr}}
.top{display:flex;gap:10px;align-items:center}
input,select{font:inherit;color:var(--ink);padding:6px 9px;border:1px solid var(--line);border-radius:8px;background:var(--soft);min-width:0}
input[type=text],input[type=password],input:not([type]){width:100%}
input:focus-visible,select:focus-visible,.btn:focus-visible{outline:2px solid var(--ac);outline-offset:1px}
input[type=checkbox]{width:auto;margin-right:8px;accent-color:var(--ac)}
.chip{display:inline-flex;align-items:center;gap:6px;font-size:13px}.chip i{width:9px;height:9px;border-radius:50%;background:var(--mut)}
.tags{display:flex;gap:6px;flex-wrap:wrap}.tag{background:var(--sec);border-radius:6px;padding:1px 8px;font-size:12px}.tag.me{background:var(--btn);color:var(--btnink)}
.btn{all:unset;cursor:pointer;background:var(--btn);color:var(--btnink);border-radius:8px;padding:7px 14px;font-size:13.5px;align-self:flex-start}
.btn.sec{background:var(--sec);color:var(--ink)}.btn.bad{background:var(--bad);color:#fff}.btn[disabled]{opacity:.5;cursor:default}
.aviso{background:color-mix(in srgb,var(--bad) 12%,var(--panel));border:1px solid color-mix(in srgb,var(--bad) 45%,var(--line));border-radius:12px;padding:12px 16px;margin-bottom:16px}
.tw{background:var(--panel);border:1px solid var(--line);border-radius:12px;overflow-x:auto;margin-top:14px}
table{width:100%;border-collapse:collapse}th,td{text-align:left;padding:9px 14px;border-bottom:1px solid var(--line);font-size:14px}
th{color:var(--mut);font-weight:500}tr:last-child td{border:0}
.dot2{display:inline-block;width:9px;height:9px;border-radius:50%;margin-right:8px}
.vazio{color:var(--mut)}[hidden]{display:none!important}
.f{display:grid;gap:10px;max-width:480px;margin-top:10px}label.chk{display:flex;align-items:center}
.row input.g{flex:1;min-width:130px}.num{width:92px}
ol{padding-left:20px;margin:12px 0;max-width:64ch;color:var(--mut)}
.leg{display:flex;gap:18px;font-size:13px;color:var(--mut);margin-bottom:6px}.leg i{display:inline-block;width:18px;height:3px;border-radius:2px;margin-right:6px;vertical-align:middle}
.vel{height:190px}
#toast{position:fixed;right:22px;bottom:22px;background:var(--btn);color:var(--btnink);padding:10px 16px;border-radius:10px;font-size:14px;opacity:0;transform:translateY(8px);transition:opacity .2s,transform .2s;pointer-events:none}
#toast.on{opacity:1;transform:none}
.tag.risco{background:color-mix(in srgb,var(--bad) 18%,var(--panel));color:var(--bad)}
.prog{height:10px;border-radius:99px;background:var(--sec);overflow:hidden}.prog i{display:block;height:100%;width:0;border-radius:99px;background:var(--ac);transition:width .4s}
.dica{font-size:13px;margin-top:2px}.sg{display:flex;flex-direction:column;gap:3px}
.hb{display:grid;grid-template-columns:78px 1fr 46px;gap:10px;align-items:center;font-size:13px;margin:7px 0}.hb div{height:10px;border-radius:99px;background:var(--sec);overflow:hidden}.hb div i{display:block;height:100%;background:var(--ac)}
.row input[type=search]{flex:1;min-width:200px}input[type=search]{width:100%}
.dev select{align-self:flex-start;max-width:100%}
.acts{display:flex;gap:8px;flex-wrap:wrap}
.senha{font:600 22px/1.3 Consolas,"Cascadia Mono",monospace;letter-spacing:.04em;background:var(--soft);border:1px dashed var(--line);border-radius:10px;padding:12px 14px;word-break:break-all;min-height:52px}
.ck{display:flex;gap:10px;align-items:flex-start;padding:8px 0;border-bottom:1px solid var(--line)}.ck:last-child{border:0}.ck input{margin:4px 0 0}
.rede{display:flex;gap:10px;align-items:center;flex-wrap:wrap;padding:10px 0;border-bottom:1px solid var(--line)}.rede:last-child{border:0}.rede input[type=text]{flex:1;min-width:160px}
/* ---- visual 8.5: camada de acabamento (só aparência) ---- */
:root{--sh:0 1px 2px rgba(13,55,64,.05),0 6px 18px rgba(13,55,64,.06);--rd:14px}
html[data-t=dark]{--sh:0 1px 2px rgba(0,0,0,.3),0 6px 18px rgba(0,0,0,.28)}
body{background:radial-gradient(1200px 500px at 85% -10%,color-mix(in srgb,var(--ac) 9%,transparent),transparent 70%),var(--bg)}
aside{background:linear-gradient(180deg,color-mix(in srgb,var(--side) 100%,#fff 4%),var(--side) 55%,color-mix(in srgb,var(--side) 100%,#000 18%))}
.logo{font-size:19px;letter-spacing:-.01em}.logo svg,.logo img{filter:drop-shadow(0 2px 6px rgba(0,0,0,.25))}
nav button{position:relative;transition:background .15s,color .15s}
nav button:hover{background:rgba(255,255,255,.09);color:#fff}
nav button[aria-current=true]{background:linear-gradient(90deg,rgba(255,255,255,.18),rgba(255,255,255,.08))}
nav button[aria-current=true]::before{content:"";position:absolute;left:-14px;top:8px;bottom:8px;width:4px;border-radius:0 4px 4px 0;background:var(--ac)}
nav .gn{opacity:.5;font-weight:600}
.foot{gap:7px;padding:8px 4px 0;border-top:1px solid rgba(255,255,255,.1)}
.foot #redeNome{font-size:12px!important;opacity:.85;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.seg button{padding:4px 0;font-size:12px}
.usr{display:grid;gap:6px;margin-top:8px}.usr #quem{margin:0!important;font-size:12px!important;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;opacity:.8}
.usr2{display:grid;grid-template-columns:1fr 1fr;gap:6px}.usr2:has(#lnkAdm[hidden]){grid-template-columns:1fr}
.usr2 .btn{margin:0!important;width:auto!important;text-align:center;padding:6px 8px;background:rgba(255,255,255,.1);color:#fff;font-size:12.5px;border-radius:9px;transition:background .15s}
.usr2 .btn:hover{background:rgba(255,255,255,.2)}
main{padding:32px 38px 70px}
.hero,.card,.pc,.tw{border-radius:var(--rd);box-shadow:var(--sh)}
.hero{padding:28px 32px 24px;position:relative;overflow:hidden}
.hero::before{content:"";position:absolute;inset:0 0 auto 0;height:4px;background:linear-gradient(90deg,var(--ac),color-mix(in srgb,var(--ac) 30%,var(--info)))}
.lvl{width:16px;height:16px;box-shadow:0 0 0 6px rgba(128,128,128,.16)}
h1{font-size:36px;letter-spacing:-.025em}
h2{font-size:18px;margin:34px 0 14px;letter-spacing:-.01em}
.card{transition:box-shadow .15s,transform .15s,border-color .15s}
.grid>.card:hover,#lista .dev:hover{box-shadow:0 2px 4px rgba(13,55,64,.06),0 10px 26px rgba(13,55,64,.1);transform:translateY(-1px)}
.stats{gap:44px}.stats b{font-size:27px;letter-spacing:-.02em}
.v{font-size:32px;letter-spacing:-.02em}
.btn{border-radius:10px;padding:8px 16px;font-weight:500;transition:filter .15s,transform .05s,box-shadow .15s;box-shadow:0 1px 2px rgba(13,55,64,.15)}
.btn:hover{filter:brightness(1.12)}.btn:active{transform:translateY(1px)}.btn.sec{box-shadow:none}.btn.sec:hover{filter:brightness(.95)}
input,select{border-radius:10px;padding:8px 11px;transition:border-color .15s,box-shadow .15s}
input:focus,select:focus{border-color:var(--ac);box-shadow:0 0 0 3px var(--acs)}
.tag{border-radius:99px;padding:2px 10px}
.badge{box-shadow:0 1px 3px rgba(0,0,0,.25);font-weight:600}
th{font-size:12px;text-transform:uppercase;letter-spacing:.05em;font-weight:600}
tbody tr{transition:background .12s}tbody tr:hover{background:var(--soft)}
.prog{height:12px}.hb div{height:12px}
.aviso{box-shadow:var(--sh)}
.hi{padding:12px 0}
#toast{border-radius:12px;box-shadow:0 8px 28px rgba(0,0,0,.28)}
@media(prefers-reduced-motion:reduce){*{transition:none!important}}
@media(max-height:960px){nav button{padding:6px 12px}nav .gn{padding:8px 12px 1px!important}nav .gn:first-child{padding-top:0!important}aside{padding-top:14px;padding-bottom:10px;gap:2px}.logo{margin-bottom:12px}.foot{gap:5px;padding-top:6px}.usr{margin-top:4px}}
@media(max-width:780px){.ir{display:none}nav button[aria-current=true]::before{display:none}main{padding:20px 16px 60px}.foot{border:0}}
@media(prefers-reduced-motion:reduce){#toast{transition:none}.prog i{transition:none}}
@media(max-width:780px){body{grid-template-columns:1fr}aside{position:static;height:auto;flex-direction:row;flex-wrap:wrap;align-items:center}nav{flex-direction:row;flex-wrap:wrap;overflow:visible}nav .gn{display:none}.logo{margin:0 12px 0 0}.foot{display:none}main{padding:18px 14px}h1{font-size:28px}}
#invPrint{display:none}
@media print{body.imprimindo>*:not(#invPrint){display:none!important}body.imprimindo{display:block;background:#fff;color:#000}body.imprimindo #invPrint{display:block}
#invPrint table{width:100%;border-collapse:collapse;font-size:11px}#invPrint th,#invPrint td{border:1px solid #999;padding:3px 5px;text-align:left}#invPrint h2{margin:0 0 6px;font-size:16px}}
/* ---- visual 9.1: central de controle (só aparência) ---- */
html[data-t=dark]{--bg:#090f15;--panel:#101923;--soft:#0c141c;--ink:#e9f1f5;--mut:#8ca2b0;--line:#1d2b38;--side:#060b10;--sideink:#8ea6b3;--ac:#3be3b5;--acs:rgba(59,227,181,.16);--warn:#ffbf47;--bad:#ff6b6b;--info:#6aa9ff;--btn:#3be3b5;--btnink:#04211a;--sec:#182532;--sh:0 0 0 1px rgba(255,255,255,.015),0 10px 30px rgba(0,0,0,.35)}
html[data-t=dark] body{background:radial-gradient(900px 420px at 80% -8%,rgba(59,227,181,.07),transparent 70%),var(--bg)}
html[data-t=dark] aside{background:linear-gradient(180deg,#08111a,#060b10)}
body{grid-template-columns:228px 1fr}
:root{--rd:12px;--rg:20px}
.hero{border-radius:var(--rg);padding:22px 28px 18px}
.hero::before{display:none}
.hero .trace{height:104px}
h1{font-size:32px}
.stats b{font-weight:600}
.tiles{display:grid;grid-template-columns:repeat(auto-fit,minmax(210px,1fr));gap:14px;margin:16px 0 0}
.tile{all:unset;box-sizing:border-box;cursor:pointer;display:grid;gap:3px;padding:16px 18px 15px 20px;border-radius:var(--rg);background:var(--panel);border:1px solid var(--line);box-shadow:var(--sh);position:relative;overflow:hidden;transition:border-color .15s}
.tile::before{content:"";position:absolute;left:0;top:0;bottom:0;width:5px;background:var(--mut)}
.tile.ok::before{background:var(--ac)}.tile.warn::before{background:var(--warn)}.tile.bad::before{background:var(--bad)}
.tile:hover{border-color:color-mix(in srgb,var(--ac) 45%,var(--line))}.tile:focus-visible{outline:2px solid var(--ac);outline-offset:2px}
.tile .tn{color:var(--mut);font-size:13px;display:flex;align-items:center;gap:7px}.tile .tn svg{width:16px;height:16px;stroke:currentColor;fill:none;stroke-width:1.9;stroke-linecap:round;stroke-linejoin:round}
.tile .tv{font-size:34px;font-weight:300;letter-spacing:-.03em;line-height:1.15}.tile .tvs{font-size:24px;line-height:1.5}.tile .tv small{font-size:15px;font-weight:500;color:var(--mut);margin-left:4px;letter-spacing:0}
.tile.ok .tv{color:var(--ac)}.tile.warn .tv{color:var(--warn)}.tile.bad .tv{color:var(--bad)}
.tile .ts{color:var(--mut);font-size:13px}
.aten{margin-top:16px;border-radius:var(--rg);padding:12px 16px;border:1px solid var(--line);background:var(--panel);display:flex;gap:10px;flex-wrap:wrap;align-items:center}
.aten.ok{border-color:color-mix(in srgb,var(--ac) 35%,var(--line))}
.aten .at{font-weight:600;margin-right:4px}
.aten button{all:unset;cursor:pointer;display:inline-flex;align-items:center;gap:7px;padding:5px 12px;border-radius:99px;font-size:13.5px;background:var(--sec)}
.aten button i{width:8px;height:8px;border-radius:50%;background:var(--warn)}.aten button.bad i{background:var(--bad)}
.aten button:hover{filter:brightness(1.15)}.aten button:focus-visible{outline:2px solid var(--ac)}
.cc2{display:grid;grid-template-columns:minmax(0,1.6fr) minmax(260px,1fr);gap:14px;margin-top:14px}
@media(max-width:980px){.cc2{grid-template-columns:1fr}}
.cc2 .card{border-radius:var(--rg);padding:16px 18px}
.mapa{position:relative}.mapa canvas{height:340px;cursor:default}
#mpTip{position:absolute;pointer-events:none;background:var(--bg);border:1px solid var(--line);border-radius:10px;padding:6px 10px;font-size:12.5px;white-space:nowrap;box-shadow:var(--sh);opacity:0;transition:opacity .1s;z-index:2}
.cc2r{display:grid;gap:14px;align-content:start}
.saude{display:flex;align-items:center;gap:16px;cursor:pointer}
.saude svg{flex:none;width:96px;height:96px}.saude .sn{font-size:26px;font-weight:300}
.lg24{display:flex;gap:14px;flex-wrap:wrap;color:var(--mut);font-size:12.5px;margin-top:6px}.lg24 i{display:inline-block;width:10px;height:10px;border-radius:3px;margin-right:5px;vertical-align:-1px}
#tl24{height:46px;margin-top:10px}
#gResumo .card{border-radius:var(--rg)}
.pc,.tw{border-radius:var(--rg)}
@media(max-width:780px){body{grid-template-columns:1fr}.hero .trace{height:90px}}
/* ---- visual 9.3: lista de aparelhos alinhada ---- */
.rsr{grid-template-columns:30px 40px minmax(150px,1.5fr) 120px minmax(120px,1fr) 240px}
.rsr .rx{justify-content:flex-end}
.rsr.novo{box-shadow:inset 4px 0 0 var(--warn),var(--sh)}
/* ---- visual 9.4: notas e itens de segurança ---- */
#sgNota,#dgNota,#emNum{font-weight:300!important;letter-spacing:-.03em}
/* ---- visual 9.7: diagnóstico e velocidade ---- */
#dgPartes{grid-template-columns:repeat(auto-fit,minmax(260px,1fr))}
.card.parte,.card.vc{position:relative;overflow:hidden}
.card.parte{padding-left:20px}
.card.parte::before,.card.vc::before{content:"";position:absolute;background:var(--mut)}
.card.parte::before{left:0;top:0;bottom:0;width:5px}
.card.parte.p-ok::before{background:var(--ac)}.card.parte.p-atencao::before{background:var(--warn)}.card.parte.p-ruim::before{background:var(--bad)}
.card.vc::before{left:0;right:0;top:0;height:4px}
.card.vc .v{font-size:40px;font-weight:300;letter-spacing:-.03em}
.card.vc-d::before{background:var(--ac)}.card.vc-d .v{color:var(--ac)}
.card.vc-u::before{background:var(--info)}.card.vc-u .v{color:var(--info)}
#vBtn{display:none}
#vPing,#vPingR,#vJit,#vLink{font-weight:400}
.gv{grid-template-columns:repeat(auto-fit,minmax(200px,1fr))}
.card.sg{position:relative;padding-left:20px;overflow:hidden}
.card.sg::before{content:"";position:absolute;left:0;top:0;bottom:0;width:5px;background:var(--mut)}
.card.sg.n-ruim::before{background:var(--bad)}
.card.sg.n-aviso::before{background:var(--warn)}
.card.sg.n-ok::before{background:var(--ac)}
.card.sg.n-info::before{background:var(--info)}
.card.sg .dot2{display:none}
@media(max-width:900px){.rsr{grid-template-columns:30px 40px 1fr}.rsr .rx{justify-content:flex-start}}

</style></head><body>
<aside><div class="logo"><svg width="30" height="30" viewBox="0 0 30 30" aria-hidden="true"><rect width="30" height="30" rx="8" fill="#10a07c"/><rect x="6" y="17" width="4" height="7" rx="1.5" fill="#fff"/><rect x="13" y="12" width="4" height="12" rx="1.5" fill="#fff"/><rect x="20" y="6" width="4" height="18" rx="1.5" fill="#fff"/></svg><span>Sentinela<small id="verMarca" style="display:block;font-size:11px;font-weight:400;opacity:.7"></small></span></div>
<button class="ir" id="btnIr" type="button" aria-label="Ir para uma função (Ctrl+K)"><svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="11" cy="11" r="7"/><path d="M20 20l-3.5-3.5"/></svg><span>Ir para…</span><kbd>Ctrl K</kbd></button>
<nav id="nav">
<div class="gn" aria-hidden="true">Início</div>
<button data-a="geral" aria-current="true"><svg viewBox="0 0 24 24" aria-hidden="true"><polyline points="3 12 7 12 10 4 14 20 17 12 21 12"/></svg><span>Visão geral</span></button>
<button data-a="ocorr"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3l9 16H3z"/><path d="M12 10v4"/><path d="M12 17h.01"/></svg><span>O que aconteceu</span></button>
<button data-a="diag"><svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="9"/><path d="M12 7v5l3 2"/></svg><span>Diagnóstico</span></button>
<div class="gn" aria-hidden="true">Minha rede</div>
<button data-a="aparelhos"><svg viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="4" width="18" height="12" rx="2"/><path d="M8 20h8M12 16v4"/></svg><span>Aparelhos</span><span class="badge" id="nNovo" hidden></span></button>
<button data-a="roteador"><svg viewBox="0 0 24 24" aria-hidden="true"><rect x="3" y="14" width="18" height="6" rx="2"/><path d="M7 17h.01M12 14V9M8.5 6.5a5 5 0 0 1 7 0"/></svg><span>Roteador</span></button>
<button data-a="historico"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 17a8 8 0 1 1 16 0"/><path d="M12 17l4-6"/></svg><span>Velocidade</span></button>
<div class="gn" aria-hidden="true">Proteção</div>
<button data-a="seguranca"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3l8 3v6c0 5-3.5 8-8 9-4.5-1-8-4-8-9V6z"/><path d="M9 12l2 2 4-4"/></svg><span>Segurança</span><span class="badge" id="nSeg" hidden></span></button>
<button data-a="empresa"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 21V5l8-2v18M12 8h8v13M8 8h.01M8 12h.01M8 16h.01M16 12h.01M16 16h.01M3 21h18"/></svg><span>Empresa</span><span class="badge" id="nEmp" hidden></span></button>
<div class="gn" aria-hidden="true">Ferramentas</div>
<button data-a="ferramentas"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M14.7 6.3a4 4 0 0 0-5 5L3 18l3 3 6.7-6.7a4 4 0 0 0 5-5l-2.7 2.7-2.3-.7-.7-2.3z"/></svg><span>Ferramentas</span></button>
<button data-a="otimizacao"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M13 2L4 14h7l-1 8 9-12h-7z"/></svg><span>Otimização</span></button>
<button data-a="limpeza"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 7h16M9 7V4h6v3M6 7l1 13h10l1-13M10 11v6M14 11v6"/></svg><span>Limpeza</span></button>
<div class="gn" aria-hidden="true">Sistema</div>
<button data-a="registro"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M8 6h13M8 12h13M8 18h13M3 6h.01M3 12h.01M3 18h.01"/></svg><span>Registro</span></button>
<button data-a="alertas"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 16v-5a6 6 0 0 1 12 0v5l2 2H4z"/><path d="M10 21h4"/></svg><span>Alertas</span></button>
<button data-a="config"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 7h10M18 7h2M4 17h2M10 17h10"/><circle cx="16" cy="7" r="2"/><circle cx="8" cy="17" r="2"/></svg><span>Configurações</span></button>
</nav>
<div class="foot"><div class="mut" id="redeNome" style="color:#d6e8e5;font-size:12.5px"></div><div class="pill"><i id="pillDot"></i><span id="pillT">Medindo…</span></div>
<div class="seg" role="group" aria-label="Aparência"><button data-t="auto" aria-pressed="true">Auto</button><button data-t="claro" aria-pressed="false">Claro</button><button data-t="escuro" aria-pressed="false">Escuro</button></div></div><div class="usr"><div class="mut" id="quem"></div><div class="usr2"><a class="btn sec" id="lnkAdm" href="/admin" hidden style="text-decoration:none;display:block">Administração</a><button class="btn sec" id="btnBloq" type="button">Sair</button></div></div></aside>
<main>
<div class="aviso" id="redeAv" hidden><span id="redeAvT"></span> <button class="btn" id="redeAutBtn" style="margin-left:10px">Esta rede é minha: procurar aparelhos</button></div>
<section id="geral"><div class="aviso" id="upd" hidden><span id="updT"></span> <button class="btn" id="updBtn" style="margin-left:10px">Atualizar agora</button></div><div class="hero"><h1><span class="lvl" id="lvl"></span><span id="ver">Medindo a conexão…</span></h1><p class="sub" id="sub"></p>
<canvas class="trace" id="trace" role="img" aria-label="Gráfico da latência até o roteador"></canvas>
<div class="axis"><span id="axL"></span><span>agora</span></div>
<div class="stats"><div><b id="sA">-</b><span>agora</span></div><div><b id="sM">-</b><span>média</span></div><div><b id="sP">-</b><span>pico</span></div><div><b id="sL">-</b><span>perda de pacotes</span></div><div><b id="sT">-</b><span>uso agora (Mbps)</span></div></div></div>
<div class="aten" id="gAten" aria-live="polite"></div><div class="tiles" id="gTiles"></div>
<div class="cc2"><div class="card mapa"><div class="spread"><div class="n">Mapa da rede</div><span class="mut" id="mpTxt"></span></div><canvas id="mapa" role="img" aria-label="Mapa da rede"></canvas><div id="mpTip"></div></div>
<div class="cc2r"><div class="card saude" id="gSaude" role="button" tabindex="0" aria-label="Abrir o diagnóstico"></div><div class="card"><div class="n">Últimas 24 horas</div><canvas id="tl24" role="img" aria-label="Faixa das últimas 24 horas com quedas e lentidões"></canvas><div class="lg24"><span><i style="background:var(--ac);opacity:.35"></i>Normal</span><span><i style="background:var(--warn)"></i>Lentidão</span><span><i style="background:var(--bad)"></i>Queda</span></div><div class="mut" id="tlTxt" style="margin-top:8px"></div></div></div></div>
<h2>Em detalhe</h2><div class="grid" id="gResumo"></div>
<h2>O que aconteceu</h2><div class="card" id="hist"><div class="row" style="margin-bottom:6px"><label for="hFiltro" class="mut">Mostrar:</label><select id="hFiltro"><option value="">Tudo</option><option value="p">Só problemas</option></select><span class="mut" id="hRes"></span></div>
<div id="hLista"></div><div class="row" style="margin-top:8px"><button class="btn sec" id="hMais" type="button">Ver mais</button><button class="btn sec" id="hReg" type="button">Abrir o registro completo</button></div></div>
<h2>Este computador</h2><div class="pc" id="pcInfo"></div>
<h2>Saída para a internet</h2><div class="grid" id="outros"></div></section>
<section id="empresa" hidden><h2 style="margin-top:0">Empresa: como estão as coisas</h2>
<div class="card" style="display:flex;gap:18px;align-items:center;flex-wrap:wrap"><div><div class="v" id="emNum" style="font-size:44px;margin:0">-</div><div class="mut" id="emTxt"></div></div>
<div class="acts" style="margin-left:auto"><button class="btn sec" id="emCopiar" type="button">Copiar resumo</button></div></div>
<div id="emGrupos"></div>
<h2>Serviços monitorados</h2><div class="card"><div class="mut" style="max-width:72ch">Cadastre o que importa para a empresa: servidores, impressoras, o sistema, a VPN. A Sentinela confere a cada 15 segundos e avisa (no registro, no Windows e no Telegram, se estiver ligado) quando algo sai do ar, com a causa provável. Sem porta, ela só testa se o aparelho responde. Com porta, testa se o serviço aceita conexão.</div>
<div id="emLista" style="margin-top:12px"></div>
<div class="row" style="margin-top:12px;flex-wrap:wrap"><select id="emTipo" aria-label="Tipo de serviço"><option value="0">Aparelho (só ping)</option><option value="443">Site ou sistema web (443)</option><option value="80">Site sem https (80)</option><option value="445">Arquivos do Windows (445)</option><option value="3389">Área de trabalho remota (3389)</option><option value="1433">Banco SQL Server (1433)</option><option value="3306">Banco MySQL (3306)</option><option value="9100">Impressora (9100)</option><option value="53">DNS (53)</option><option value="22">SSH (22)</option><option value="">Outra porta…</option></select>
<input id="emNome" maxlength="30" placeholder="Nome (ex.: Servidor de arquivos)" aria-label="Nome" style="max-width:240px"><input id="emHost" maxlength="60" placeholder="Endereço (IP ou nome)" aria-label="Endereço" style="max-width:210px"><input id="emPorta" type="number" min="0" max="65535" placeholder="Porta" aria-label="Porta" style="max-width:100px"><input id="emGrupo" maxlength="20" placeholder="Grupo (ex.: Matriz)" aria-label="Grupo" list="emGrupoLista" style="max-width:160px"><datalist id="emGrupoLista"></datalist>
<button class="btn sec" id="emAdd" type="button">Adicionar</button></div>
<div class="row" style="margin-top:12px"><button class="btn" id="emSalvar" type="button">Salvar lista</button><span class="mut" id="emMsg"></span></div></div></section>
<section id="ocorr" hidden><h2 style="margin-top:0">O que aconteceu na rede</h2>
<div class="mut" style="max-width:75ch;margin-bottom:12px">Aqui você descobre se a internet caiu por causa da operadora, do roteador, do Wi-Fi do computador ou do DNS. A Sentinela guarda o que mediu na hora de cada queda e aponta o lado provável.</div>
<div class="vmodo apt" role="group" aria-label="Período" style="margin-bottom:14px"><button class="btn sec" id="ocP1" type="button" aria-pressed="false">24 horas</button><button class="btn sec" id="ocP7" type="button" aria-pressed="true">7 dias</button><button class="btn sec" id="ocP30" type="button" aria-pressed="false">30 dias</button></div>
<div class="card" id="ocVer" style="margin-bottom:14px"></div>
<div class="grid" id="ocPor" style="margin-bottom:14px"></div>
<div class="card" style="margin-bottom:14px"><b>E agora?</b><div class="mut" style="margin:4px 0 8px">Mede neste instante roteador, internet e DNS e diz onde está o problema.</div><div id="ocAgora"></div><div class="acts" style="margin-top:10px"><button class="btn" id="ocRodar" type="button">Descobrir agora</button></div></div>
<div class="row" style="margin-bottom:10px;justify-content:space-between;flex-wrap:wrap"><h2 style="margin:0">Ocorrências</h2><select id="ocFiltro" aria-label="Filtrar ocorrências"><option value="">Todas</option><option value="operadora">Só operadora</option><option value="roteador">Só roteador</option><option value="wifi">Só Wi-Fi do computador</option><option value="dns">Só DNS</option><option value="lentidao">Só lentidões</option></select></div>
<div id="ocLista"></div>
<div class="mut" style="margin-top:12px;max-width:75ch">Como saber: se o computador não alcança o roteador, a falha é da sua casa. Se alcança o roteador mas não a internet, é da operadora ou do modem. Quedas curtas costumam ser o modem reiniciando. Para reclamar com a operadora, gere o relatório na aba Velocidade.</div></section>
<section id="diag" hidden><h2 style="margin-top:0">Diagnóstico da rede</h2>
<div class="card" style="display:flex;gap:24px;align-items:center;flex-wrap:wrap"><div><div class="v" id="dgNota" style="font-size:48px;margin:0">-</div><div class="mut" id="dgTxt"></div></div>
<div style="flex:1;min-width:240px"><div class="prog"><i id="dgBar"></i></div><div class="mut" id="dgDisp" style="margin-top:8px"></div></div></div>
<div id="dgPartes" class="grid" style="margin-top:14px"></div>
<h2>Minha internet está lenta: por quê?</h2><div class="card"><div class="mut" style="max-width:72ch">A Sentinela compara o que o roteador e a internet responderam nos últimos minutos e diz em qual trecho está o problema.</div>
<div id="dgRes" style="margin-top:12px"></div><div class="acts" style="margin-top:12px"><button class="btn" id="dgRodar">Diagnosticar agora</button></div></div>
<h2>Melhores e piores horários</h2><div class="card"><div class="mut" style="max-width:72ch">Tempo de resposta típico da internet em cada hora do dia, nos últimos 7 dias. Barras menores são melhores.</div>
<div id="dgHoras" style="margin-top:12px"></div><div class="mut" id="dgHorasTxt" style="margin-top:8px;font-weight:600"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="dgHorasBtn">Atualizar</button></div></div>
<h2>Quem está usando a internet agora</h2><div class="card"><div class="mut" style="max-width:72ch">Programas com conexões abertas para a internet neste computador. É a quantidade de conexões, não a velocidade: serve para achar quem está ativo.</div>
<div class="tw" id="dgAppsT" hidden><table><thead><tr><th>Programa</th><th>Conexões</th></tr></thead><tbody id="dgApps"></tbody></table></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="dgAppsBtn">Ver agora</button></div></div>
<h2>Caminho até um site (rota)</h2><div class="card"><div class="mut" style="max-width:72ch">Mostra por quais pontos a conexão passa até chegar ao site e quanto cada um demora. O primeiro é o seu roteador; se o tempo salta logo depois, o atraso está na operadora.</div>
<div class="row" style="margin:12px 0"><input id="dgHost" placeholder="ex.: google.com" value="google.com" aria-label="Site para testar" style="max-width:260px"></div>
<div class="tw" id="dgRotaT" hidden><table><thead><tr><th>Salto</th><th>Endereço</th><th>Tempo</th></tr></thead><tbody id="dgRota"></tbody></table></div><div class="mut" id="dgRotaTxt" style="margin-top:8px"></div>
<div class="acts" style="margin-top:12px"><button class="btn sec" id="dgRotaBtn">Traçar rota</button></div></div>
<h2>Teste de ping</h2><div class="card"><div class="mut" style="max-width:72ch">Envia 20 pings e mostra mínimo, média, máximo, oscilação e perda. Escolha "Roteador" para medir só o trecho entre este computador e o roteador (placa de rede e Wi-Fi), ou um site para medir até a internet.</div>
<div class="row" style="margin:12px 0"><select id="pgAlvo" aria-label="Destino do ping"><option value="roteador">Roteador</option><option value="8.8.8.8">Google (8.8.8.8)</option><option value="1.1.1.1">Cloudflare (1.1.1.1)</option><option value="google.com">google.com</option><option value="outro">Outro…</option></select><input id="pgHost" placeholder="ex.: uol.com.br" aria-label="Outro destino" style="max-width:220px" hidden></div>
<div class="stats" id="pgStats" hidden><div><b id="pgMin">-</b><span>mínimo</span></div><div><b id="pgMed">-</b><span>média</span></div><div><b id="pgMax">-</b><span>máximo</span></div><div><b id="pgJit">-</b><span>oscilação</span></div><div><b id="pgPerda">-</b><span>perda</span></div></div>
<canvas class="strip" id="pgStrip" style="margin-top:12px" hidden></canvas><div class="mut" id="pgTxt" style="margin-top:8px"></div>
<div class="acts" style="margin-top:12px"><button class="btn sec" id="pgBtn">Testar ping</button></div></div>
<h2>A Sentinela está medindo certo?</h2><div class="card"><div class="mut" style="max-width:72ch">Confere cada fonte de dados (roteador, internet, DNS, servidor de velocidade, leituras do Windows, atualizações) e mostra o que está funcionando e o que não. Assim você sabe de onde vem cada número.</div>
<div id="auLista" style="margin-top:12px;display:grid;gap:6px"></div><div class="mut" id="auTxt" style="margin-top:8px;font-weight:600"></div>
<div class="acts" style="margin-top:12px"><button class="btn" id="auBtn">Verificar tudo</button></div></div></section>
<section id="aparelhos" hidden><div class="aviso" id="aviso" hidden></div><h2 style="margin-top:0">Aparelhos conectados</h2><div class="mut" id="dinfo" style="margin-bottom:12px"></div>
<div class="vmodo apt" role="group" aria-label="Como ver os aparelhos" style="margin-bottom:14px"><button class="btn sec" id="apTabRes" type="button" aria-pressed="true">Resumo</button><button class="btn sec" id="apTabDet" type="button" aria-pressed="false">Detalhes completos</button></div>
<div class="row" id="apBarra" style="margin-bottom:14px"><input id="dBusca" type="search" autocomplete="off" placeholder="Buscar por nome, IP, fabricante ou tipo" aria-label="Buscar aparelho"><select id="dFiltro" aria-label="Filtrar aparelhos"><option value="">Todos</option><option value="online">Só online</option><option value="novo">Só novos</option><option value="desc">Só desconhecidos</option><option value="falta">Faltam conferir</option><option value="conf">Só conferidos</option><option value="vig">Só vigiados</option></select><select id="dGrupo" aria-label="Filtrar por grupo" hidden></select><div class="vmodo" id="vmGrp" role="group" aria-label="Como mostrar os aparelhos"><button class="btn sec" id="vmLista" type="button" aria-pressed="true">Lista</button><button class="btn sec" id="vmCards" type="button" aria-pressed="false">Cartões</button></div><button class="btn sec" id="btnReid">Identificar de novo</button><button class="btn sec" id="btnRot">Abrir painel do roteador</button></div><div class="card" id="usoPc" hidden style="margin-bottom:14px"></div>
<div class="card" id="chkBox" style="margin-bottom:14px" hidden><div class="row" style="justify-content:space-between;flex-wrap:wrap"><b id="chkT"></b><span class="row"><button class="btn sec" id="chkFalta" type="button">Ver só os que faltam</button></span></div><div id="chkBarra" role="progressbar" aria-valuemin="0" aria-valuemax="100" style="height:10px;border-radius:6px;background:var(--line);overflow:hidden;margin:8px 0 4px"><div id="chkFill" style="height:100%;width:0;background:var(--ac)"></div></div><div class="mut" id="chkD">Marque a caixa de cada aparelho que você reconhece como seu.</div></div>
<div class="row" id="invBar" style="margin-bottom:8px;flex-wrap:wrap"><button class="btn sec" id="invModo" type="button" aria-pressed="false">Modo inventário: desligado</button><button class="btn sec" id="invTodos" type="button">Marcar todos como confiáveis</button><button class="btn sec" id="invCsv" type="button">Exportar inventário (CSV)</button><button class="btn sec" id="invImp" type="button">Imprimir inventário</button></div>
<div class="mut" id="invAjuda" style="margin-bottom:12px;max-width:80ch"></div><datalist id="dlGrupos"></datalist>
<div class="grid" id="lista"></div></section>
<section id="seguranca" hidden><h2 style="margin-top:0">Segurança da rede</h2>
<div class="card" style="display:flex;gap:24px;align-items:center;flex-wrap:wrap"><div><div class="v" id="sgNota" style="font-size:48px;margin:0">-</div><div class="mut" id="sgTxt"></div></div>
<div style="flex:1;min-width:220px"><div class="prog"><i id="sgBar"></i></div><div class="mut" id="sgQuando" style="margin-top:8px"></div></div>
<div class="acts"><button class="btn" id="sgBtn">Verificar agora</button><button class="btn sec" id="sgRel">Criar relatório</button></div></div>
<div class="mut" style="margin:12px 0 0;max-width:72ch">As verificações leem as configurações deste computador e o que a rede mostra. Nenhuma senha é testada e nada é alterado. A nota vai de 0 a 100.</div>
<div id="sgLista" style="margin-top:14px;display:grid;gap:10px"></div>
<h2>Vigia de mudanças no Windows</h2><div class="card"><div class="mut" style="max-width:72ch">Invasores se mantêm dentro de um computador criando programas de inicialização, serviços, tarefas agendadas ou usuários. O Sentinela guarda uma foto do que existe hoje e avisa quando algo novo aparece. Confere a cada 20 minutos.</div>
<div id="psRes" style="margin-top:12px;display:grid;gap:8px"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="psBtn" type="button">Verificar agora</button></div></div>
<h2>Correções com um clique</h2><div class="card"><div class="mut" style="max-width:72ch">O Sentinela confere configurações do Windows que invasores exploram. Cada ponto fraco tem um botão que corrige (o Windows pede a sua confirmação de administrador). Se algo que estava certo piorar, você é avisado.</div>
<div id="audRes" style="margin-top:12px;display:grid;gap:8px"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="audBtn" type="button">Verificar agora</button></div></div>
<div id="saudeAlerta" style="display:grid;gap:8px;margin-bottom:12px"></div><h2>Ameaças do Windows Defender</h2><div class="card"><div class="mut" style="max-width:72ch">O Sentinela lê o histórico do antivírus do Windows a cada 15 minutos e avisa quando ele encontra algo novo, inclusive quando não consegue resolver sozinho.</div>
<div id="dfRes" style="margin-top:12px;display:grid;gap:8px"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="dfBtn" type="button">Verificar agora</button></div></div>
<h2>Conexões suspeitas</h2><div class="card"><div class="mut" style="max-width:72ch">A cada 5 minutos o Sentinela olha quais programas estão falando com a internet e avisa os que parecem de invasor: programas sem assinatura em pastas temporárias, ferramentas do Windows usadas para baixar vírus e portas típicas de invasão.</div>
<div id="cxRes" style="margin-top:12px;display:grid;gap:8px"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="cxBtn" type="button">Verificar agora</button></div></div>
<h2>Tentativas de login erradas</h2><div class="card"><div class="mut" style="max-width:72ch">Mostra quem errou a senha neste computador nas últimas 24 horas. Muitos erros do mesmo aparelho indicam alguém tentando adivinhar a senha. O Windows pede confirmação de administrador porque esse registro é protegido.</div>
<div id="lgRes" style="margin-top:12px;display:grid;gap:8px"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="lgBtn" type="button">Ver tentativas</button></div></div>
<h2>Isca na rede</h2><div class="card"><div class="mut" style="max-width:72ch">O Sentinela abre portas falsas que nenhum aparelho seu usa. Se algum aparelho da rede bater nelas, ele está explorando a rede, e você é avisado. A isca nunca responde nada. Quando ligar, o Windows pode perguntar se libera o acesso: escolha <b>Redes privadas</b>.</div>
<label class="ck" style="margin-top:12px"><input type="checkbox" id="iscaOn"><span>Ligar a isca neste computador</span></label>
<div class="mut" id="iscaSt" style="margin-top:8px"></div><div id="iscaRes" style="margin-top:12px;display:grid;gap:8px"></div><div id="iscaBloq" style="margin-top:12px;display:grid;gap:8px"></div><div class="mut" style="margin-top:10px;max-width:72ch">O bloqueio vale só para este computador (regra no Firewall do Windows, que você pode desfazer aqui). Para proteger a rede toda, bloqueie o aparelho no roteador.</div></div>
<h2>Como a Sentinela se protege</h2><div class="card"><ul class="mut" style="padding-left:20px;max-width:75ch;display:grid;gap:4px">
<li>Só aceita conexões deste computador, nunca da rede nem da internet.</li>
<li>Exige uma chave de abertura e um cookie de sessão que o navegador não consegue ler.</li>
<li>Recusa pedidos de outros sites, de endereços estranhos ou sem o formato esperado.</li>
<li>Roda isolada: não carrega código de pastas ao redor, usa só o que vem com o Python.</li>
<li>Guarda o token do Telegram criptografado com a sua conta do Windows.</li>
<li>Só varre redes privadas e nunca testa senhas.</li>
<li>Confere ao abrir se os próprios arquivos continuam os do instalador.</li>
<li>Conta e registra as tentativas suspeitas de acesso.</li>
<li>Limita as conexões ao mesmo tempo e lembra o bloqueio de senha mesmo se a Sentinela for reiniciada.</li></ul>
<div class="n" style="margin-top:14px">Conferência ao vivo</div><div id="prLista" style="display:grid;gap:10px;margin-top:8px"></div></div></section>
<section id="otimizacao" hidden><h2 style="margin-top:0">Otimização da rede</h2>
<div class="card" id="rpCard" style="margin-bottom:16px"><div class="n">Atalho de reparo</div><div class="mut" style="max-width:72ch;margin-top:4px">Para quando a internet “trava” só neste computador. O reparo rápido limpa o cache de nomes (DNS). O reparo completo também limpa a lista de endereços da rede e renova o IP do computador: pede permissão de administrador ao Windows e a conexão pode cair por alguns segundos. Nada é apagado nem desinstalado.</div>
<div class="acts" style="margin-top:12px"><button class="btn" id="rpBtn" type="button">Reparo rápido</button><button class="btn sec" id="rpBtn2" type="button">Reparo completo (administrador)</button><button class="btn sec" id="rpBtn3" type="button">Reiniciar a conexão de rede</button></div>
<div id="rpConf" hidden style="margin-top:10px;padding:10px 12px;border:1px solid var(--warn);border-radius:10px"><div>A internet vai cair por uns 10 a 40 segundos neste computador e o Windows vai pedir sua permissão. Continuar?</div><div class="acts" style="margin-top:8px"><button class="btn" id="rpSim" type="button">Sim, reiniciar</button><button class="btn sec" id="rpNao" type="button">Cancelar</button></div></div>
<details style="margin-top:10px"><summary>Como reiniciar o roteador</summary><ol class="mut" style="margin:8px 0 0 18px;max-width:72ch"><li>Desligue o roteador da tomada (ou do botão de energia).</li><li>Espere 30 segundos.</li><li>Ligue de novo e aguarde de 1 a 3 minutos até as luzes se firmarem.</li><li>A Sentinela registra a queda e mostra quando a internet voltou, na aba Visão geral.</li></ol><div class="mut" style="margin-top:6px">A Sentinela não consegue reiniciar o roteador sozinha: isso exigiria guardar a senha do painel dele, o que seria um risco.</div></details>
<div id="rpRes" style="margin-top:10px"></div></div>
<div id="otRec" style="display:grid;gap:10px"></div>
<div class="grid" style="margin-top:16px"><div class="card"><div class="n">Chamadas de vídeo e jogos</div><div class="v" id="otQ">-</div><div class="mut" id="otQt"></div></div>
<div class="card"><div class="n">Uso agora neste computador</div><div class="v" id="otT">-</div><div class="mut">Mbps baixando e enviando</div></div>
<div class="card"><div class="n">Plano contratado</div><div class="v" id="otPlano">-</div><div class="mut" id="otPlanoT"></div></div></div>
<h2>Canal do Wi-Fi</h2><div class="card"><div id="otCanal"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="btnCanal">Analisar agora</button></div></div>
<h2>Erros do Windows (7 dias)</h2><div class="card"><div class="mut" style="max-width:72ch">O Windows anota tudo o que dá errado: disco, desligamento inesperado, tela azul, programa que travou. Aqui eles aparecem explicados e com o que fazer. O Sentinela confere a cada 6 horas e avisa no Telegram só dos problemas graves.</div>
<div id="evRes" style="margin-top:12px;display:grid;gap:8px"></div><details id="evOutrosD" hidden style="margin-top:10px"><summary>Outros erros que se repetiram</summary><div id="evOutros" style="margin-top:8px;display:grid;gap:6px"></div></details>
<div class="acts" style="margin-top:12px"><button class="btn sec" id="evBtn" type="button">Ler agora</button></div></div>
<h2>Saúde do computador</h2><div class="card"><div class="mut" style="max-width:72ch">Memória, disco e tempo ligado, para saber se a lentidão é do computador e não da rede.</div>
<div id="pcRes" style="margin-top:12px;display:grid;gap:8px"></div><div class="tw" id="pcTopT" hidden style="margin-top:12px"><table><thead><tr><th>Programas que mais usam memória</th><th>Memória</th></tr></thead><tbody id="pcTop"></tbody></table></div>
<div class="acts" style="margin-top:12px"><button class="btn sec" id="pcBtn">Verificar agora</button></div></div>
<h2>Programas que iniciam com o Windows</h2><div class="card"><div class="mut" style="max-width:72ch">Quanto mais programas abrem sozinhos, mais demora para o computador ficar pronto. Desativar aqui é o mesmo que fazer no Gerenciador de Tarefas e dá para reativar a qualquer momento. Não apaga nada.</div>
<div class="tw" id="inT" hidden style="margin-top:12px"><table><thead><tr><th>Programa</th><th>Comando</th><th></th></tr></thead><tbody id="inLista"></tbody></table></div><div class="mut" id="inTxt" style="margin-top:8px"></div>
<div class="acts" style="margin-top:12px"><button class="btn sec" id="inBtn">Atualizar lista</button></div></div>
<h2>Velocidade do DNS</h2><div class="card"><div class="mut" style="max-width:70ch">O DNS traduz nomes de sites em endereços. Um DNS lento atrasa o início de cada página.</div><div class="tw" id="otDnsT" hidden><table><thead><tr><th>Servidor</th><th>Endereço</th><th>Tempo</th><th>Falhas</th></tr></thead><tbody id="otDns"></tbody></table></div><div id="otDnsRec" style="margin-top:10px;font-weight:600"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="btnDns">Testar DNS</button><button class="btn" id="btnDnsUsar" hidden>Trocar agora</button><button class="btn sec" id="btnDnsVoltar" hidden>Voltar ao DNS anterior</button></div>
<label class="ck" style="margin-top:14px"><input type="checkbox" id="dnsAuto"><span>Trocar sozinha quando achar um DNS bem mais rápido (testa a cada 6 horas)</span></label>
<div class="mut" id="dnsCtl" style="margin-top:8px;max-width:72ch"></div>
<div class="mut" style="margin-top:8px;max-width:72ch">Só são usados Cloudflare, Google, Quad9, OpenDNS e AdGuard. Para trocar, o Windows pede a confirmação de administrador, e a Sentinela confere se o novo DNS responde: se não responder, ela desfaz sozinha. Em computador de empresa (com domínio) a troca automática fica desligada.</div></div>
<h2>Estabilidade com a internet ocupada</h2><div class="card"><div class="mut" style="max-width:70ch">Mede quanto a latência sobe quando alguém está baixando algo pesado (o chamado bufferbloat). Usa até 80 MB e leva uns 10 segundos.</div><div id="otCarga" style="margin-top:10px"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="btnCarga">Testar agora</button></div></div></section>
<section id="limpeza" hidden><h2 style="margin-top:0">Limpeza de cache</h2>
<p class="mut" style="max-width:72ch">Caches antigos são uma causa comum de sites que não abrem, aparelhos que somem da lista ou conexão lenta depois de trocar de DNS. Aqui você limpa os do computador e vê como limpar o do roteador.</p>
<div class="card" style="display:flex;gap:16px;align-items:center;flex-wrap:wrap;margin:14px 0"><div style="flex:1;min-width:240px"><div class="n">Limpar tudo de uma vez</div><div class="mut">DNS, nomes do Windows e aparelhos da rede. Não derruba a conexão.</div></div><button class="btn" id="lpTudo">Limpar tudo</button></div>
<div class="grid" id="lpLista"></div>
<h2>Espaço no disco e arquivos desnecessários</h2><div class="card"><div class="mut" style="max-width:72ch">Mostra quanto cada tipo de sobra ocupa e só apaga o que você marcar. A Sentinela só mexe em uma lista fixa de pastas do seu usuário (temporários, cache de navegador, relatórios de erro), nunca em Documentos, Downloads, senhas ou histórico, e pula tudo que estiver em uso.</div>
<div class="prog" style="margin-top:12px"><i id="lxBar"></i></div><div class="mut" id="lxLivre" style="margin-top:6px"></div>
<div class="tw" id="lxT" hidden style="margin-top:12px"><table><thead><tr><th></th><th>O que é</th><th>Tamanho</th></tr></thead><tbody id="lxLista"></tbody></table></div>
<div class="mut" id="lxTxt" style="margin-top:8px;font-weight:600"></div>
<div class="acts" style="margin-top:12px"><button class="btn sec" id="lxAnalisar">Analisar</button><button class="btn" id="lxLimpar" hidden>Limpar selecionados</button></div></div>
<h2>Cache do roteador</h2><div class="card"><div class="mut" style="max-width:72ch">O roteador também guarda um cache (DNS e tabela de conexões) e, depois de semanas ligado, pode ficar lento ou travar. Por segurança a Sentinela não guarda a senha dele, então não consegue limpá-lo sozinha. O jeito mais seguro:</div>
<ol><li>Desligue o roteador da tomada.</li><li>Espere 30 segundos (isso esvazia a memória dele).</li><li>Ligue de novo e espere uns 2 minutos até o Wi-Fi voltar.</li><li>Volte aqui e rode Otimização &gt; Testar DNS para comparar.</li></ol>
<div class="mut" style="max-width:72ch">Dica: muitos roteadores têm "Reinício automático" ou "Agendamento" no painel. Programe para a madrugada, uma vez por semana.</div>
<div class="acts" style="margin-top:12px"><button class="btn sec" id="lpRot">Abrir painel do roteador</button></div></div></section>
<section id="roteador" hidden><h2 style="margin-top:0">Roteador e senhas</h2>
<div class="tiles" id="rtTiles"></div>
<h3>Vigia do roteador</h3><div class="card"><div class="mut" style="max-width:72ch">A Sentinela grava como o seu roteador está hoje (endereço físico, DNS que ele entrega, portas abertas e identificação da página) e avisa se algo mudar. É assim que se descobre um roteador alterado por golpistas ou um recurso remoto ligado sem você saber.</div>
<div id="rvTxt" style="margin-top:10px;font-weight:600"></div><div id="rvLista"></div>
<div class="acts" style="margin-top:12px"><button class="btn" id="rvAgora" type="button">Verificar agora</button><button class="btn sec" id="rvAceitar" type="button" hidden>Aceitar como normal</button></div><div class="mut" id="rvQuando" style="margin-top:8px"></div></div>
<h3>O roteador está aguentando?</h3><div class="card"><div class="mut" style="max-width:72ch">Não dá para olhar dentro do roteador, então a Sentinela faz a prova: mede quanto ele demora para responder parado e durante um download pesado (uns 12 segundos, usa de 30 a 120 MB). Se ele fica muito mais lento ou perde pacotes quando a rede enche, ele está sofrendo com o fluxo de dados.</div>
<div id="rcBox" style="margin-top:10px"></div><div class="acts" style="margin-top:12px"><button class="btn" id="rcBtn" type="button">Testar o roteador agora</button></div></div>
<div class="card"><div class="n" id="rtTitulo">Seu roteador</div><div class="mut" id="rtInfo"></div><div class="acts" style="margin-top:12px"><button class="btn sec" id="rtAbrir">Abrir painel do roteador</button></div></div>
<h2>Senha do Wi-Fi atual</h2><div class="card"><div class="mut" style="max-width:72ch">Mostra a senha do Wi-Fi em que este computador está conectado, lida do próprio Windows. Ela só aparece aqui, por 30 segundos: não é salva, não vai para o histórico nem para o Telegram. Atenção: é a senha do Wi-Fi, não a de entrada no painel do roteador (essa costuma estar na etiqueta embaixo dele).</div>
<div class="senha" id="wfSenha" aria-live="polite">Oculta</div><div class="mut" id="wfInfo" style="margin-top:6px"></div>
<div class="acts" style="margin-top:12px"><input id="wfPw" type="password" autocomplete="off" maxlength="128" placeholder="Senha do painel" aria-label="Senha do painel para mostrar a senha do Wi-Fi" style="max-width:220px"><button class="btn" id="wfMostrar">Mostrar senha do Wi-Fi</button><button class="btn sec" id="wfCopiar">Copiar</button><button class="btn sec" id="wfOcultar">Ocultar</button></div></div>
<h2>Gerar uma senha forte</h2><div class="card"><div class="mut" style="max-width:72ch">A Sentinela não consegue entrar no seu roteador para trocar a senha por você: cada marca é diferente e isso exigiria guardar a senha do painel dele, o que seria um risco. Em vez disso, ela cria uma senha forte aqui e te guia na troca. A senha só aparece nesta tela: não é salva nem enviada.</div>
<div class="row" style="margin:14px 0"><label>Tipo <select id="pwTipo" aria-label="Tipo de senha"><option value="facil">Fácil de digitar (letras e números, em grupos)</option><option value="max">Máxima (com símbolos)</option></select></label><label>Tamanho <input class="num" type="number" id="pwTam" min="12" max="63" value="16"></label></div>
<div class="senha" id="pwSenha" aria-live="polite">Clique em Gerar senha</div><div class="mut" id="pwForca" style="margin-top:6px"></div>
<div class="acts" style="margin-top:12px"><button class="btn" id="pwGerar">Gerar senha</button><button class="btn sec" id="pwCopiar">Copiar</button></div></div>
<h2>Como trocar</h2><div class="card"><ol style="margin:0 0 8px"><li>Clique em Abrir painel do roteador e entre com o usuário e a senha atuais (costumam estar na etiqueta embaixo do aparelho).</li><li>Procure a senha do Wi-Fi (em Wi-Fi, Sem fio ou WLAN) e cole a senha nova. Confirme que a segurança é WPA2-AES ou WPA3.</li><li>Troque também a senha do painel do roteador (em Administração, Sistema ou Senha). Ela é diferente da do Wi-Fi.</li><li>Salve. O Wi-Fi vai reiniciar e todos os seus aparelhos vão precisar da senha nova.</li><li>Volte aqui e clique em Já troquei.</li></ol><div class="mut" id="rtMarca"></div>
<div class="acts" style="margin-top:12px"><button class="btn" id="rtTrocou">Já troquei</button></div><div class="mut" id="rtQuando" style="margin-top:8px"></div></div>
<h2>Lista de cuidados com o roteador</h2><div class="card"><div class="mut" id="rtProg"></div><div id="rtLista"></div></div></section>
<section id="ferramentas" hidden><h2 style="margin-top:0">Ferramentas de rede</h2>
<div class="mut" style="max-width:74ch;margin-bottom:12px">Ferramentas para investigar a rede. Só leem informações, exceto o Wake-on-LAN, que envia um sinal para ligar um aparelho.</div>
<div class="card" id="ftRotaC"><div class="n">Rota até a internet (traceroute)</div><div class="mut">Mostra cada salto entre este computador e o destino, com o atraso de cada um. Aponta se o problema está no seu Wi-Fi, no roteador ou na operadora.</div>
<div class="row" style="margin-top:10px"><input id="ftDest" type="text" list="ftDests" value="1.1.1.1" maxlength="80" autocomplete="off" aria-label="Destino da rota" style="max-width:280px"><datalist id="ftDests"><option value="1.1.1.1"><option value="8.8.8.8"><option value="google.com"><option value="exemplo.com.br"></datalist><button class="btn" id="ftTrace" type="button">Traçar rota</button><span class="mut" id="ftTraceSt"></span></div>
<div id="ftTraceRes" style="margin-top:12px"></div></div>
<div class="card" style="margin-top:14px"><div class="spread"><div class="n">Conexões ativas deste computador</div><button class="btn sec" id="ftConexBt" type="button">Atualizar</button></div><div class="mut">Quem está falando com a internet agora: o programa, o endereço e a porta. Serve para achar programas que você não reconhece.</div>
<div id="ftConexRes" style="margin-top:10px"></div></div>
<div class="card" style="margin-top:14px"><div class="spread"><div class="n">Redes Wi-Fi por perto</div><button class="btn sec" id="ftWifiBt" type="button">Procurar agora</button></div><div class="mut">Mostra as redes que o computador enxerga, com sinal, canal e tipo de proteção. Só lê o que o Windows já lista: não tenta entrar em nenhuma. Avisa de redes sem senha e de redes falsas com o nome da sua.</div><div id="ftWifiRes" style="margin-top:10px"></div></div>
<div class="card" style="margin-top:14px"><div class="spread"><div class="n">Operadora: CGNAT e roteador duplo</div><button class="btn sec" id="ftNatBt" type="button">Verificar</button></div><div class="mut">Descobre se a operadora compartilha o seu IP (CGNAT) ou se há dois roteadores em sequência. Explica por que câmeras, jogos e acesso de fora de casa não funcionam.</div><div id="ftNatRes" style="margin-top:10px"></div></div>
<div class="grid" style="margin-top:14px"><div class="card"><div class="n">Teste de porta</div><div class="mut">Tenta conectar a uma porta de um aparelho ou site, a partir deste computador.</div><div class="row" style="margin-top:8px"><input id="ftPtHost" type="text" value="192.168.0.1" maxlength="80" autocomplete="off" aria-label="Endereço" style="max-width:190px"><input id="ftPtPorta" type="text" value="80" maxlength="5" inputmode="numeric" autocomplete="off" aria-label="Porta" style="max-width:80px"><button class="btn" id="ftPtBt" type="button">Testar</button></div><div id="ftPtRes" style="margin-top:8px"></div></div>
<div class="card"><div class="n">Certificado de um site</div><div class="mut">Confere se o certificado HTTPS está válido e quando vence. Útil para o site ou o sistema da empresa.</div><div class="row" style="margin-top:8px"><input id="ftCtHost" type="text" value="www.google.com" maxlength="80" autocomplete="off" aria-label="Site" style="max-width:220px"><button class="btn" id="ftCtBt" type="button">Verificar</button></div><div id="ftCtRes" style="margin-top:8px"></div></div></div>
<div class="card" style="margin-top:14px"><div class="n">Consulta DNS</div><div class="mut" style="max-width:76ch">Pergunta diretamente a um servidor DNS qual é o endereço (A), o e-mail (MX), os servidores do domínio (NS), textos (TXT), serviços (SRV, usado pelo domínio do Windows) ou o nome de um IP (PTR). Compara o que cada servidor responde.</div>
<div class="row" style="margin-top:8px"><input id="ftDnN" type="text" value="google.com" maxlength="100" autocomplete="off" aria-label="Nome a consultar" style="max-width:240px"><select id="ftDnT" aria-label="Tipo de registro"><option>A</option><option>AAAA</option><option>MX</option><option>NS</option><option>TXT</option><option>CNAME</option><option>SRV</option><option>PTR</option></select><select id="ftDnS" aria-label="Servidor DNS"><option value="1.1.1.1">Cloudflare (1.1.1.1)</option><option value="8.8.8.8">Google (8.8.8.8)</option><option value="9.9.9.9">Quad9 (9.9.9.9)</option><option value="roteador">Roteador</option><option value="outro">Outro…</option></select><input id="ftDnO" type="text" placeholder="IP do servidor" maxlength="15" autocomplete="off" aria-label="IP do servidor DNS" style="max-width:150px" hidden><button class="btn" id="ftDnBt" type="button">Consultar</button></div>
<div id="ftDnRes" style="margin-top:10px"></div></div>
<div class="card" style="margin-top:14px"><div class="spread"><div class="n">Tamanho máximo de pacote (MTU)</div><button class="btn sec" id="ftMtuBt" type="button">Medir</button></div><div class="mut" style="max-width:76ch">Descobre o maior pacote que passa pela sua internet sem ser cortado. Um valor baixo demais faz alguns sites abrirem pela metade, e a VPN ou a operadora podem baixá-lo. Leva uns 15 segundos.</div><div id="ftMtuRes" style="margin-top:10px"></div></div>
<div class="card" style="margin-top:14px"><div class="n">Ligar um aparelho pela rede (Wake-on-LAN)</div><div class="mut">Envia o sinal para ligar um computador desligado. Só funciona se o aparelho estiver ligado por cabo e com o recurso ativado na BIOS e na placa de rede.</div><div class="row" style="margin-top:8px"><select id="ftWolSel" aria-label="Aparelho"></select><button class="btn" id="ftWolBt" type="button">Enviar sinal</button></div><div id="ftWolRes" class="mut" style="margin-top:8px"></div></div>
<div class="grid" style="margin-top:14px"><div class="card"><div class="spread"><div class="n">IP público</div><button class="btn sec" id="ftIpBt" type="button">Atualizar</button></div><div class="v" id="ftIp">-</div><div class="mut" id="ftIpT"></div><div id="ftIpH" class="mut" style="margin-top:6px"></div><div class="mut" style="margin-top:6px">Consulta feita ao www.cloudflare.com, a cada 30 minutos.</div></div>
<div class="card"><div class="n">Calculadora de sub-rede</div><div class="mut">Digite um endereço com prefixo (192.168.1.0/24) ou com máscara (192.168.1.10 255.255.255.0).</div><input id="ftSub" type="text" value="192.168.1.0/24" maxlength="40" autocomplete="off" aria-label="Endereço e máscara" style="margin-top:8px"><div id="ftSubRes" style="margin-top:8px;display:grid;gap:3px"></div></div></div>
<div class="card" style="margin-top:14px"><div class="spread"><div class="n">Configuração de rede deste computador</div><button class="btn sec" id="ftRedeBt" type="button">Ler de novo</button></div><div id="ftRedeRes" style="margin-top:8px"></div></div></section>
<section id="historico" hidden><h2 style="margin-top:0">Velocidade da internet</h2>
<div class="row" style="margin:-4px 0 14px"><button class="btn" id="vBtnTopo" type="button">Testar agora</button><button class="btn sec" id="vAjusta" type="button">Ajustar o teste automático</button><span class="mut">Cada teste usa até cerca de 90 MB.</span></div>
<div class="grid"><div class="card vc vc-d"><div class="n">Download</div><div class="v" id="vD">-</div><div class="mut" id="vData"></div></div>
<div class="card vc vc-u"><div class="n">Upload</div><div class="v" id="vU">-</div></div>
<div class="card"><button class="btn" id="vBtn">Testar agora</button><div class="mut" style="margin-top:8px" id="vNota"></div><div id="vErro" style="color:var(--bad);font-size:13px;margin-top:6px"></div></div></div>
<div class="grid gv" style="margin-top:14px"><div class="card"><div class="n">Ping até a internet</div><div class="v" id="vPing">-</div><div class="mut">medido neste PC até 1.1.1.1</div></div>
<div class="card"><div class="n">Ping até o roteador</div><div class="v" id="vPingR">-</div><div class="mut">medido neste PC até o seu roteador</div></div>
<div class="card"><div class="n">Oscilação (jitter)</div><div class="v" id="vJit">-</div><div class="mut">variação entre um ping e outro</div></div>
<div class="card"><div class="n">Placa de rede deste PC</div><div class="v" id="vLink">-</div><div class="mut" id="vLinkT"></div></div></div>
<div class="card" style="margin-top:14px"><div class="n">Relatório para a operadora</div><div class="mut" style="max-width:72ch;margin-top:4px">Reúne os seus testes, o percentual do plano, o desempenho por horário e as quedas de internet em uma página pronta para imprimir ou mandar para a operadora. Se você mudar de operadora, compara as duas. Informe o plano e a operadora em Configurações.</div>
<div class="acts" style="margin-top:12px"><button class="btn" id="opRel30">Relatório de 30 dias</button><button class="btn sec" id="opRel7">Relatório de 7 dias</button></div></div>
<div class="card" style="margin-top:14px"><div class="n">De onde vêm esses números</div><div id="vAna" style="margin-top:8px;display:grid;gap:6px"></div></div>
<div class="card" style="margin-top:14px"><div class="leg"><span><i style="background:var(--ac)"></i>Download (Mbps)</span><span><i style="background:var(--info)"></i>Upload (Mbps)</span></div><canvas class="vel" id="velGraf" role="img" aria-label="Histórico dos testes de velocidade"></canvas><div class="mut" id="velVazio"></div><div class="axis"><span id="vAxL"></span><span id="vAxR"></span></div></div>
<div class="tw"><table><thead><tr><th>Quando</th><th>Download (Mbps)</th><th>Upload (Mbps)</th><th>Observação</th></tr></thead><tbody id="vLista"></tbody></table></div>
<h2>Quedas de conexão</h2><div class="mut">Uma queda é registrada quando o roteador ou a internet ficam sem resposta por alguns segundos.</div>
<div class="tw"><table><thead><tr><th>Início</th><th>Fim</th><th>Duração</th><th>Onde foi</th></tr></thead><tbody id="qLista"></tbody></table></div><h2>Consumo de dados</h2><div class="card"><div class="mut" style="max-width:72ch">Quanto este computador baixou e enviou, contado enquanto a Sentinela está aberta. Útil se o seu plano tem limite de franquia.</div>
<div class="stats" style="margin-top:12px"><div><b id="duH">-</b><span>hoje</span></div><div><b id="du7">-</b><span>últimos 7 dias</span></div><div><b id="duM">-</b><span>neste mês</span></div></div>
<div id="duGraf" style="margin-top:14px"></div><div class="mut" id="duTxt" style="margin-top:6px"></div></div>
</section>
<section id="registro" hidden><h2 style="margin-top:0">Registro do que aconteceu</h2>
<div class="row" style="margin-bottom:4px"><label for="rFiltro" class="mut">Mostrar:</label><select id="rFiltro"><option value="">Tudo</option><option value="aparelho">Aparelhos</option><option value="queda">Quedas</option><option value="velocidade">Velocidade</option><option value="lentidao">Lentidão</option><option value="servico">Serviços</option><option value="alerta">Alertas</option><option value="seguranca">Segurança</option><option value="otimizacao">Otimização</option><option value="sistema">Sistema</option></select><button class="btn sec" id="btnPasta">Abrir a pasta dos arquivos</button><button class="btn sec" id="btnDiagArq" type="button" title="Cria um arquivo de texto com o estado da Sentinela, sem senhas nem nomes de aparelhos, para mostrar à TI">Gerar diagnóstico</button></div>
<div class="mut">Os últimos 500 eventos ficam guardados só neste computador.</div>
<div class="tw"><table><thead><tr><th>Quando</th><th>Tipo</th><th>O que aconteceu</th></tr></thead><tbody id="rLista"></tbody></table></div></section>
<section id="alertas" hidden><h2 style="margin-top:0">Alertas no celular (Telegram)</h2>
<p class="mut" style="max-width:64ch">Você recebe uma mensagem quando um aparelho novo entra na rede e quando a conexão volta depois de uma queda, com o horário e o tempo fora do ar.</p>
<ol><li>No Telegram, abra o contato @BotFather, envie /newbot, siga as perguntas e copie o token que ele mostrar.</li><li>Procure o seu novo bot e mande qualquer mensagem para ele.</li><li>Abra o contato @userinfobot e copie o número do campo Id: é o seu chat id.</li></ol>
<div class="f"><div class="chip"><i id="tgDot"></i><span id="tgOn"></span></div>
<input id="tok" type="password" autocomplete="off" placeholder="Token do bot" aria-label="Token do bot"><input id="chat" autocomplete="off" placeholder="Seu chat id" aria-label="Chat id">
<div class="row"><button class="btn" id="btnSalvar">Salvar</button><button class="btn sec" id="btnTeste">Enviar teste</button><button class="btn sec" id="btnRemover">Desligar alertas</button></div>
<div class="mut">O token fica guardado só neste computador, criptografado com a sua conta do Windows, e nunca é mostrado de volta na tela.</div></div></section>
<section id="config" hidden><h2 style="margin-top:0">Configurações</h2>
<h3>Minha conta</h3><div class="f"><div class="mut" style="max-width:64ch">Você entrou com o seu usuário e senha. Trocar a senha encerra as suas outras sessões. A senha do Wi-Fi só aparece se você digitar a sua senha de novo. Quem administra contas usa a página Administração.</div>
<input id="spAtual" type="password" autocomplete="current-password" maxlength="128" placeholder="Senha atual" aria-label="Senha atual"><input id="spNova" type="password" autocomplete="new-password" maxlength="128" placeholder="Senha nova (mínimo 8 caracteres)" aria-label="Senha nova"><input id="spConf" type="password" autocomplete="new-password" maxlength="128" placeholder="Repita a senha nova" aria-label="Repita a senha nova">
<div class="row"><button class="btn" id="spTrocar" type="button">Trocar senha</button><button class="btn sec" id="spBloq" type="button">Sair agora</button></div></div>
<h3>Verificação em dois passos</h3><div class="f"><div class="mut" id="tfStatus" style="max-width:64ch"></div>
<input id="tfSenha" type="password" autocomplete="current-password" maxlength="128" placeholder="Sua senha (para ativar ou desativar)" aria-label="Sua senha">
<div id="tfBox" hidden><div class="mut" style="max-width:64ch">No aplicativo autenticador do celular (Google Authenticator, Microsoft Authenticator, Authy...), escolha adicionar conta digitando uma chave e use esta:</div><div id="tfSeg" style="font:600 17px Consolas,monospace;letter-spacing:1px;user-select:all;word-break:break-all"></div></div>
<input id="tfCod" inputmode="numeric" maxlength="7" autocomplete="one-time-code" placeholder="Código de 6 dígitos" aria-label="Código de 6 dígitos" hidden>
<div class="row"><button class="btn" id="tfIni" type="button">Ativar</button><button class="btn" id="tfAtiv" type="button" hidden>Confirmar e ativar</button><button class="btn sec" id="tfDes" type="button" hidden>Desativar</button></div></div>
<h3>Medição</h3><div class="f"><label>Medir a conexão a cada <input class="num" type="number" id="aPing" min="2" max="30"> segundos</label>
<label>Procurar aparelhos a cada <input class="num" type="number" id="aScan" min="30" max="600"> segundos</label>
<label>Considerar a latência alta acima de <input class="num" type="number" id="aLat" min="50" max="1000"> ms</label></div>
<h3>Teste de velocidade</h3><div class="f"><label class="chk"><input type="checkbox" id="aVelOn">Fazer o teste automaticamente</label>
<label>A cada <input class="num" type="number" id="aVelMin" min="15" max="1440"> minutos (cada teste usa até cerca de 90 MB)</label>
<label class="chk"><input type="checkbox" id="aLento">Avisar se os últimos <input class="num" type="number" id="aLentoN" min="2" max="10" style="width:64px" aria-label="Quantidade de testes"> testes ficarem abaixo de <input class="num" type="number" id="aLentoP" min="30" max="100" style="width:72px" aria-label="Porcentagem do plano"> % do plano</label><div class="mut">Precisa do plano contratado (Mbps) preenchido mais abaixo, em "Velocidade contratada".</div></div>
<h3>Avisos</h3><div class="f"><label class="chk"><input type="checkbox" id="aNovo">Avisar no Telegram quando entrar um aparelho novo</label>
<label class="chk"><input type="checkbox" id="aQueda">Avisar no Telegram quando a conexão cair e voltar</label>
<label class="chk"><input type="checkbox" id="aResumo">Enviar um resumo do dia no Telegram, depois das <input class="num" type="number" id="aResHora" min="0" max="23" style="width:64px" aria-label="Hora do resumo"> h <button class="btn sec" id="btnResumo" type="button">Enviar resumo agora</button></label>
<label class="chk"><input type="checkbox" id="aBipe">Tocar um bipe quando entrar um aparelho novo</label>
<label class="chk"><input type="checkbox" id="aNotif">Mostrar avisos no Windows (aparelho novo, queda e volta da conexão)</label></div>
<h3>Computador</h3><div class="f"><label class="chk"><input type="checkbox" id="aInicio">Abrir o painel junto com o Windows</label>
<label class="chk"><input type="checkbox" id="aSegundo">Continuar vigiando em segundo plano quando eu fechar a janela</label>
<div class="mut">Com as duas opções ligadas, o painel liga sozinho com o Windows, sem abrir janela, e avisa por balão e Telegram. Para abrir a janela, use o atalho.</div></div>
<h3>Velocidade contratada</h3><div class="f"><label>Meu plano é de <input class="num" type="number" id="aPlano" min="0" max="10000"> Mbps (0 = não informar)</label></div>
<div class="f"><label>Minha operadora <input type="text" id="aOper" maxlength="40" placeholder="ex.: Vivo, Claro, Oi" style="max-width:220px"></label></div>
<div class="mut" style="max-width:70ch">Cada teste de velocidade guarda o nome da operadora. Se um dia você trocar de operadora, mude o nome aqui e o relatório compara as duas.</div>
<h3>Redes conhecidas</h3><div class="mut" style="max-width:72ch">A Sentinela guarda a lista de aparelhos separada para cada rede. Em uma rede nova ela só mede a conexão, até você autorizar a busca de aparelhos. Autorize apenas em redes suas ou com permissão de quem administra.</div><div id="redesLista" style="max-width:760px"></div>
<h3>Atualizações</h3><div class="f"><label class="chk"><input type="checkbox" id="aAuto">Instalar as atualizações sozinha</label><div class="mut">Versão instalada: <b id="verTxt"></b>. As atualizações são baixadas e instaladas pela própria Sentinela, e só valem se tiverem a assinatura digital de quem lança a versão: uma atualização adulterada é recusada. Cole abaixo o endereço de atualizações que você recebeu.</div>
<input id="aUrl" type="text" autocomplete="off" placeholder="https://.../versao.json" aria-label="Endereço de verificação de atualização"><div class="acts"><button class="btn sec" id="btnAtual">Procurar atualização agora</button><button class="btn" id="btnAtuAgora" hidden>Atualizar agora</button></div><div class="mut" id="atuTxt"></div></div>
<h3>Outros endereços para medir</h3><div class="mut">Até 5, como um servidor ou outro aparelho da sua rede. Eles aparecem na Visão geral, mas não entram no veredito.</div>
<div class="f" id="extras" style="max-width:700px"></div><div class="row" style="margin-top:10px"><button class="btn sec" id="addEx">Adicionar endereço</button></div>
<div class="row" style="margin-top:20px"><button class="btn" id="btnAjustes">Salvar configurações</button></div>
<h3 style="margin-top:34px">Privacidade</h3><div class="mut" style="max-width:64ch">Tudo fica só neste computador. Nada é enviado para fora, exceto os avisos do Telegram (se você ligar), o teste de velocidade e a consulta do IP público (ao site da Cloudflare). Os nomes dos aparelhos e as configurações não são apagados.</div>
<div class="row" style="margin-top:10px"><button class="btn bad" id="btnLimpar">Apagar histórico e registro</button><button class="btn sec" id="btnSair">Fechar o programa por completo</button></div></section>
</main><div id="toast" role="status" aria-live="polite"></div><script nonce="__NONCE__">try{if(location.search)history.replaceState(null,'',location.pathname)}catch(e){}

const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)];
const el=(t,c,x)=>{const e=document.createElement(t);if(c)e.className=c;if(x!==undefined)e.textContent=x;return e};
let TK='__TOKEN__';
const post=async(u,o,tent)=>{const r=await fetch(u,{method:'POST',headers:{'X-Token':TK,'Content-Type':'application/json'},body:JSON.stringify(o||{})});
if(r.status===401){location.reload();return {erro:'Sessão encerrada.'}}
if(r.status===409){let j={};try{j=await r.json()}catch(x){}if(j.erro==='trocar_senha'){mostrarTroca();return {erro:'Troque a senha provisória primeiro.'}}return {erro:'Sua conta é só para visualizar: peça a um administrador.'}}
if(r.status===403&&!tent){try{const e=await fetch('/api/estado');if(e.status===401){location.reload();return {erro:'Sessão encerrada.'}}if(e.ok){const j=await e.json();if(j.token){TK=j.token;return post(u,o,1)}}}catch(x){}
return {erro:'A Sentinela foi reiniciada. Feche esta janela e abra pelo atalho.'}}
return r.json()};
try{history.replaceState(null,'','/')}catch(e){}
let D=null,aba='geral',editando=false,LAT=150,tema='auto',temaOk=false,favAtual='';
const css=n=>getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const mq=matchMedia('(prefers-color-scheme: dark)');
function aplicarTema(){document.documentElement.dataset.t=(tema==='escuro'||(tema==='auto'&&mq.matches))?'dark':'light';$$('.seg button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.t===tema));render()}
mq.onchange=aplicarTema;
$$('.seg button').forEach(b=>b.onclick=async()=>{tema=b.dataset.t;aplicarTema();await post('/api/tema',{tema})});
document.documentElement.dataset.t=mq.matches?'dark':'light';
function aviso(t){const e=$('#toast');e.textContent=t;e.classList.add('on');clearTimeout(aviso.h);aviso.h=setTimeout(()=>e.classList.remove('on'),2800+String(t).length*45)}
$$('#nav button').forEach(b=>b.onclick=()=>{aba=b.dataset.a;mostrar()});
function mostrar(){$$('#nav button').forEach(b=>b.setAttribute('aria-current',b.dataset.a===aba));['geral','ocorr','diag','aparelhos','empresa','seguranca','otimizacao','limpeza','roteador','historico','registro','alertas','config','ferramentas'].forEach(i=>$('#'+i).hidden=aba!==i);if(D&&aba==='ferramentas'){const F=D.ferr||{};if(!F.rede&&!rodando('cfgrede'))post('/api/ferr-rede');if(!F.wifi&&!rodando('canais'))post('/api/ferr-wifi');if(!F.conex&&!rodando('conex'))post('/api/ferr-conex');if(!(F.ippub&&F.ippub.ip)&&!rodando('ippub'))post('/api/ferr-ippub')}if(aba==='config'&&D){carregarAjustes();redesConfig()}if(aba==='diag'&&D)abrirDiag();if(D&&aba==='otimizacao'){if(!D.manut.pc&&!rodando('pcsaude'))post('/api/pc-saude');if(!D.manut.inicio&&!rodando('inicio'))post('/api/inicio-listar')}if(D&&aba==='limpeza'&&!D.manut.lixo&&!rodando('lixo'))post('/api/lixo-analisar');render()}
const corMs=m=>m===null?css('--bad'):m<LAT*.4?css('--ac'):m<LAT?css('--warn'):css('--bad');
function tela(cv){const w=cv.width=cv.clientWidth*2,h=cv.height=cv.clientHeight*2;return w?[cv.getContext('2d'),w,h]:null}
function trace(cv,p){const t=tela(cv);if(!t)return;const[c,w,h]=t,v=p.filter(x=>x!==null),mx=Math.max(20,...v)*1.25,n=Math.max(p.length-1,1),pad=26,X=i=>i/n*w,Y=m=>h-pad-(m/mx)*(h-pad-36);
c.font='22px "Segoe UI Variable Text","Segoe UI",sans-serif';c.lineWidth=2;
[0,.5,1].forEach(f=>{const y=h-pad-f*(h-pad-36);c.strokeStyle=css('--line');c.beginPath();c.moveTo(0,y);c.lineTo(w,y);c.stroke();c.fillStyle=css('--mut');c.fillText(Math.round(mx*f)+' ms',6,y-6)});
p.forEach((x,i)=>{if(x===null){c.globalAlpha=.35;c.fillStyle=css('--bad');c.fillRect(X(i)-3,0,6,h);c.globalAlpha=1}});
const segs=[];let s=[];p.forEach((x,i)=>{if(x===null){if(s.length)segs.push(s);s=[]}else s.push(i)});if(s.length)segs.push(s);
const g=c.createLinearGradient(0,0,0,h);g.addColorStop(0,css('--acs'));g.addColorStop(1,'rgba(0,0,0,0)');
segs.forEach(s=>{c.beginPath();s.forEach((i,k)=>k?c.lineTo(X(i),Y(p[i])):c.moveTo(X(i),Y(p[i])));c.strokeStyle=css('--ac');c.lineWidth=4;c.lineJoin='round';c.stroke();c.lineTo(X(s[s.length-1]),h);c.lineTo(X(s[0]),h);c.closePath();c.fillStyle=g;c.fill()})}
function batidas(cv,p){const t=tela(cv);if(!t)return;const[c,w,h]=t,N=40,L=p.slice(-N),g=4,bw=(w-g*(N-1))/N;
for(let s=0;s<N;s++){const i=s-(N-L.length);c.fillStyle=i<0?css('--line'):corMs(L[i]);c.beginPath();c.roundRect(s*(bw+g),0,bw,h,3);c.fill()}}
function grafVel(cv,lista){const t=tela(cv);if(!t)return;const[c,w,h]=t,L=lista.slice(0,24).reverse(),v=L.flatMap(r=>[r.down,r.up]).filter(x=>x!=null),mx=Math.max(10,...v)*1.2,pad=26,n=Math.max(L.length-1,1);
c.font='22px "Segoe UI Variable Text","Segoe UI",sans-serif';c.lineWidth=2;
[0,.5,1].forEach(f=>{const y=h-pad-f*(h-pad-36);c.strokeStyle=css('--line');c.beginPath();c.moveTo(0,y);c.lineTo(w,y);c.stroke();c.fillStyle=css('--mut');c.fillText(Math.round(mx*f),6,y-6)});
[['down',css('--ac')],['up',css('--info')]].forEach(([k,cor])=>{c.strokeStyle=cor;c.fillStyle=cor;c.lineWidth=4;c.lineJoin='round';c.beginPath();let on=false;const pts=[];
L.forEach((r,i)=>{if(r[k]==null){on=false;return}const x=L.length===1?w/2:i/n*(w-24)+12,y=h-pad-(r[k]/mx)*(h-pad-36);on?c.lineTo(x,y):c.moveTo(x,y);on=true;pts.push([x,y])});c.stroke();pts.forEach(([x,y])=>{c.beginPath();c.arc(x,y,6,0,7);c.fill()})})}
function favicon(cor){if(cor===favAtual)return;favAtual=cor;const cv=document.createElement('canvas');cv.width=cv.height=64;const x=cv.getContext('2d');
x.fillStyle='#10a07c';x.beginPath();if(x.roundRect)x.roundRect(2,2,60,60,15);else x.rect(2,2,60,60);x.fill();x.fillStyle='#fff';
[[13,36,8,15],[28,26,8,25],[43,13,8,38]].forEach(b=>{x.beginPath();if(x.roundRect)x.roundRect(b[0],b[1],b[2],b[3],3);else x.rect(b[0],b[1],b[2],b[3]);x.fill()});
x.beginPath();x.arc(48,48,15,0,7);x.fillStyle='#fff';x.fill();x.beginPath();x.arc(48,48,11,0,7);x.fillStyle=cor;x.fill();
let l=$('link[rel=icon]');if(!l){l=document.createElement('link');l.rel='icon';document.head.append(l)}l.href=cv.toDataURL()}
function veredito(a){const r=a.find(x=>x.nome==='Roteador'),ext=a.filter(x=>x.nome!=='Roteador'&&!x.extra);
if(!a.length||a.every(x=>!x.pontos.length))return[3,'Medindo a conexão…',''];
if(r&&r.perda>=20)return[2,'O Wi-Fi ou o roteador está falhando','Perda de pacotes até o roteador: '+r.perda+'%. Chegue mais perto do roteador ou reinicie-o.'];
if(ext.length&&ext.every(x=>x.perda>=50))return[2,'A internet está caindo','O roteador responde, mas a saída para a internet falha. O problema provavelmente é da operadora.'];
if(ext.some(x=>x.media>LAT||x.perda>=10))return[1,'A conexão está instável','Há perda de pacotes ou latência alta nos testes de internet.'];
return[0,'Sua conexão está estável','Sem perda relevante e com latência baixa nos últimos minutos.']}
const ICONES={phone:'<rect x="7" y="2" width="10" height="20" rx="2.5"/><path d="M11 18h2"/>',tv:'<rect x="2" y="4" width="20" height="13" rx="2"/><path d="M8 21h8M12 17v4"/>',pc:'<rect x="3" y="4" width="18" height="12" rx="2"/><path d="M2 20h20"/>',router:'<rect x="3" y="14" width="18" height="6" rx="2"/><path d="M7 17h.01M12 14V9M8.5 6.5a5 5 0 0 1 7 0"/>',print:'<path d="M7 9V3h10v6M7 17H4v-7h16v7h-3"/><rect x="7" y="14" width="10" height="7"/>',outro:'<circle cx="12" cy="12" r="9"/><path d="M12 8v5M12 16.5h.01"/>'};
Object.assign(ICONES,{camera:'<rect x="2" y="7" width="14" height="10" rx="2"/><path d="M16 11l6-3v8l-6-3"/>',console:'<rect x="2" y="8" width="20" height="9" rx="4"/><path d="M7 12.5h3M8.5 11v3M15 12h.01M17.5 13h.01"/>',speaker:'<rect x="6" y="2" width="12" height="20" rx="3"/><circle cx="12" cy="14" r="3"/><path d="M12 6h.01"/>',iot:'<path d="M9 18h6M10 21h4M12 3a6 6 0 0 0-4 10.5c.8.8 1 1.5 1 2.5h6c0-1 .2-1.7 1-2.5A6 6 0 0 0 12 3z"/>',nas:'<rect x="3" y="4" width="18" height="6" rx="1.5"/><rect x="3" y="14" width="18" height="6" rx="1.5"/><path d="M7 7h.01M7 17h.01"/>',rede:'<rect x="2" y="9" width="20" height="7" rx="2"/><path d="M6 12.5h.01M10 12.5h.01M14 12.5h.01M18 12.5h.01"/>'});
const TIPO_ICONE={celular:'phone',computador:'pc',tv:'tv',impressora:'print',roteador:'router',camera:'camera',console:'console',assistente:'speaker',iot:'iot',armazenamento:'nas',rede:'rede',outro:'outro'};
function icone(k){const d=el('div','av');d.innerHTML='<svg viewBox="0 0 24 24" aria-hidden="true">'+(Object.prototype.hasOwnProperty.call(ICONES,k)?ICONES[k]:ICONES.outro)+'</svg>';return d}
const tipoChave=(v,i)=>v.meu?'computador':v.ip===i.gateway?'roteador':(v.tipo||'outro');
const tipo=(v,i)=>TIPO_ICONE[tipoChave(v,i)]||'outro';
const nomeTipo=(v,i)=>(D.tipos||{})[tipoChave(v,i)]||''
const privado=m=>/^[0-9a-f][26ae]-/.test(m);
function matiz(s){let h=0;for(const ch of s)h=(h*47+ch.charCodeAt(0)*13)%360;return`hsl(${h} 40% 40%)`}
function cabecalho(){const[nv,t,s]=veredito(D.alvos);$('#verMarca').textContent='versão '+D.versao;$('#ver').textContent=t;$('#sub').textContent=s;
const c=[css('--ac'),css('--warn'),css('--bad'),css('--mut')][nv];$('#lvl').style.background=c;$('#pillDot').style.background=c;document.title=t+' · Sentinela';favicon(c);
const m=D.alvos.find(x=>x.nome==='Roteador')||D.alvos[0];$('#pillT').textContent=nv===3?'Medindo…':(nv===0?'Conectado':nv===1?'Instável':'Sem conexão')+(m&&m.atual!=null?' · '+m.atual+' ms':'');
const nov=Object.values(D.disp).filter(v=>v.novo).length,nb=$('#nNovo');nb.hidden=!nov;nb.textContent=nov;
{const pc=D.info.pc||{},nm=pc.wifi||pc.conexao||D.rede.nome;$('#redeNome').textContent=nm?'Rede: '+nm+(pc.tipo?' ('+pc.tipo+')':''):'Sem rede'}
const av=$('#redeAv');av.hidden=!(D.rede.id&&D.rede.privada&&!D.rede.varrer);if(!av.hidden)$('#redeAvT').textContent='Rede nova: '+D.rede.nome+'. Estou só medindo a conexão. Procurar aparelhos aqui só é correto se a rede é sua ou se quem a administra permitiu.';
const ns=D.seguranca.itens.filter(x=>x.nivel==='ruim'||x.nivel==='aviso').length,sb=$('#nSeg');sb.hidden=!ns;sb.textContent=ns;
const up=D.atualizacao;$('#upd').hidden=!up.nova;if(up.nova)$('#updT').textContent='Versão '+up.nova+' disponível (você tem a '+D.versao+'). '+(up.notas||'')+(up.erro?' Não instalada: '+up.erro+'.':'');$('#updBtn').hidden=!up.nova;
const au=$('#atuTxt'),ab=$('#btnAtuAgora'),busc=rodando('atualizacao')||rodando('atualizar');ab.hidden=!up.nova;ab.disabled=busc;
au.textContent=busc?(up.nova?'Instalando a versão '+up.nova+'… a Sentinela reinicia sozinha e a janela abre de novo.':'Procurando…'):up.falha?up.falha:up.nova?('Versão '+up.nova+' encontrada.'+(up.erro?' Não instalada: '+up.erro:'')):up.checado?('Você já está na versão mais recente ('+D.versao+'). Última verificação: '+up.checado.slice(11,16)+'.'):'';
$('#tgOn').textContent=D.tg?'Alertas ligados':'Alertas desligados';$('#tgDot').style.background=D.tg?css('--ac'):css('--mut')}
function barras(p){const d=el('div','bars');d.setAttribute('role','img');const n=p>=75?4:p>=50?3:p>=25?2:1;d.setAttribute('aria-label','Sinal Wi-Fi '+p+'%');[8,12,17,22].forEach((h,i)=>{const b=el('i',i<n?'on':'');b.style.height=h+'px';d.append(b)});return d}
const IC={internet:'<path d="M2 12h20M12 2a15 15 0 0 1 0 20M12 2a15 15 0 0 0 0 20"/><circle cx="12" cy="12" r="10"/>',roteador:'<rect x="3" y="14" width="18" height="6" rx="2"/><path d="M7 17h.01M11 17h.01M8 11a6 6 0 0 1 8 0M5.5 8.5a10 10 0 0 1 13 0"/>',aparelhos:'<rect x="3" y="4" width="18" height="12" rx="2"/><path d="M8 20h8M12 16v4"/>',seguranca:'<path d="M12 3l8 3v6c0 5-3.5 8-8 9-4.5-1-8-4-8-9V6z"/><path d="M9 12l2 2 4-4"/>'};
function tile(k,nome,val,un,sub,nv,aba_){const b=el('button','tile '+nv);b.type='button';const n=el('div','tn');n.innerHTML='<svg viewBox="0 0 24 24" aria-hidden="true">'+IC[k]+'</svg>';n.append(document.createTextNode(nome));const v=el('div','tv'+(String(val).length>5?' tvs':''),val);if(un)v.append(el('small','',un));b.append(n,v,el('div','ts',sub));b.setAttribute('aria-label',nome+': '+val+' '+(un||'')+'. '+sub);b.onclick=()=>{aba=aba_;mostrar()};return b}
const dispLista=()=>Object.entries(D.disp||{}).map(([m,x])=>Object.assign({mac:m},x));
function visao91(){
const a=D.alvos||[],rot=a.find(x=>x.nome==='Roteador')||a[0],net=a.filter(x=>/^(Google DNS|Cloudflare|Site)/.test(x.nome)),netOk=net.filter(x=>x.atual!=null),netMs=netOk.length?Math.min(...netOk.map(x=>x.atual)):null;
const dg=D.diag,disp=dispLista(),on=disp.filter(x=>x.online).length,novos=disp.filter(x=>x.novo&&x.online).length,sg=D.seguranca&&D.seguranca.nota;
const T=$('#gTiles');T.textContent='';
const nvNet=!net.length?'':netMs==null?'bad':netMs<LAT*.4?'ok':netMs<LAT?'warn':'bad';
T.append(tile('internet','Internet',netMs==null?(net.length?'Fora':'-'):netMs,netMs==null?'':'ms',dg?dg.disp.h24.pct+'% online nas últimas 24 h':'Medindo…',nvNet,'ocorr'));
const nvR=!rot?'':rot.atual==null?'bad':rot.atual<LAT*.4?'ok':rot.atual<LAT?'warn':'bad';
T.append(tile('roteador','Roteador',!rot?'-':rot.atual==null?'Sem resposta':rot.atual,rot&&rot.atual!=null?'ms':'',rot?('perda de pacotes '+rot.perda+'%'):'',nvR,'roteador'));
T.append(tile('aparelhos','Aparelhos',on,'online',novos?novos+' novo(s) para conferir':(disp.length?'de '+disp.length+' conhecidos · nenhum novo':'Nenhum aparelho ainda'),novos?'warn':'ok','aparelhos'));
T.append(tile('seguranca','Segurança',sg==null?'-':sg,sg==null?'':'/100',sg==null?'Ainda não verificada':sg>=85?'Rede bem protegida':sg>=60?'Há pontos de atenção':'Precisa de atenção',sg==null?'':sg>=85?'ok':sg>=60?'warn':'bad','seguranca'));
// atenção
const A=[],q0=(D.quedas||[])[0],S=D.servicos||[],oi=(D.ocorr&&D.ocorr.itens)||[];
if(q0&&!q0.fim)A.push(['bad','Internet fora do ar desde '+q0.inicio.slice(11,16),'ocorr']);
if(oi.find(x=>x.kind==='lentidao'&&x.aberta))A.push(['warn','Roteador respondendo devagar agora','ocorr']);
if(novos)A.push(['warn',novos+' aparelho(s) novo(s) na rede','aparelhos']);
const fora=S.filter(emFora).length;if(fora)A.push(['bad',fora+' serviço(s) da empresa fora do ar','empresa']);
if(sg!=null&&sg<60)A.push(['warn','Segurança precisa de atenção','seguranca']);
if(D.atualizacao&&D.atualizacao.nova)A.push(['warn','Nova versão '+D.atualizacao.nova+' disponível','config']);
const AT=$('#gAten');AT.textContent='';AT.className='aten'+(A.length?'':' ok');
if(!A.length){AT.append(el('span','at','Tudo certo.'),el('span','mut','Nada precisa da sua atenção agora.'))}else{AT.append(el('span','at','Precisa de atenção:'));A.forEach(([n,t,ab])=>{const b=el('button',n);b.type='button';b.append(el('i'),document.createTextNode(t));b.onclick=()=>{aba=ab;mostrar()};AT.append(b)})}
// saúde
const SA=$('#gSaude');SA.textContent='';if(dg&&dg.nota){const n=dg.nota.nota,cor=n==null?'--mut':n>=70?'--ac':n>=50?'--warn':'--bad',c=2*Math.PI*40,d=n==null?0:c*n/100;
const w=el('div');w.innerHTML='<svg viewBox="0 0 100 100" role="img" aria-label="Saúde da rede: '+(n==null?'medindo':n+' de 100')+'"><circle cx="50" cy="50" r="40" fill="none" stroke="'+css('--sec')+'" stroke-width="9"/><circle cx="50" cy="50" r="40" fill="none" stroke="'+css(cor)+'" stroke-width="9" stroke-linecap="round" stroke-dasharray="'+d.toFixed(1)+' '+c.toFixed(1)+'" transform="rotate(-90 50 50)"/><text x="50" y="58" text-anchor="middle" font-size="26" font-weight="300" fill="'+css('--ink')+'">'+(n==null?'-':n)+'</text></svg>';
const t=el('div');t.append(el('div','n','Saúde da rede'),el('div','mut',dg.nota.texto||'Medindo…'),el('div','mut','Online em 7 dias: '+dg.disp.d7.pct+'%'));SA.append(w.firstChild,t);SA.onclick=()=>{aba='diag';mostrar()}}
linha24();mapaRede()}
function linha24(){const cv=$('#tl24'),t=tela(cv);if(!t)return;const[c,w,h]=t,N=96,sw=w/N,fim=Date.now(),ini=fim-864e5,oi=(D.ocorr&&D.ocorr.itens)||[];
c.clearRect(0,0,w,h);const bh=h*.55;for(let i=0;i<N;i++){c.fillStyle=css('--acs');c.fillRect(i*sw+1,0,sw-2,bh)}
const pinta=(it,cor)=>{const i0=new Date(it.inicio.replace(' ','T')).getTime(),f0=it.fim?new Date(it.fim.replace(' ','T')).getTime():fim;if(isNaN(i0)||f0<ini)return;const x0=Math.max(0,(i0-ini)/864e5*w),x1=Math.min(w,Math.max(x0+sw*.6,(f0-ini)/864e5*w));c.fillStyle=css(cor);c.fillRect(x0,0,x1-x0,bh)};
oi.filter(x=>x.kind==='lentidao').forEach(x=>pinta(x,'--warn'));oi.filter(x=>x.kind==='queda').forEach(x=>pinta(x,'--bad'));
c.fillStyle=css('--mut');c.font='22px "Segoe UI Variable Text","Segoe UI",sans-serif';[['há 24 h',0],['há 12 h',.5],['agora',1]].forEach(([s,f])=>{c.textAlign=f===0?'left':f===1?'right':'center';c.fillText(s,f*w,h-4)});
const r=D.ocorr&&D.ocorr.r1;$('#tlTxt').textContent=r?r.texto:''}
let mpNos=[],mpT=0,mpRaf=0;const REDUZ=matchMedia('(prefers-reduced-motion: reduce)').matches;
function mapaCalc(w,h){const disp=dispLista().filter(x=>x.online||(x.ultima&&Date.now()-new Date(x.ultima.replace(' ','T')).getTime()<6048e5)).sort((a,b)=>(b.online-a.online)||String(a.mac).localeCompare(b.mac));
const cx=w/2,cy=h*.52,RX=w*.41,RY=Math.min(h*.33,h-cy-70),nos=[],on=disp.length>7;nos.push({k:'net',x:cx,y:h*.1,r:34,nome:'Internet'});nos.push({k:'rot',x:cx,y:cy,r:44,nome:'Roteador'});
const n=disp.length,a0=-Math.PI/2+.7,a1=-Math.PI/2+2*Math.PI-.7;disp.forEach((d,i)=>{const f=n===1?.5:i/(n-1),ang=a0+f*(a1-a0),rr=on&&i%2?.58:1;nos.push({k:'dev',x:cx+Math.cos(ang)*RX*rr,y:cy+Math.sin(ang)*RY*rr,r:d.meu?22:18,d,nome:(d.nome||d.fab||d.ip||'Aparelho')})});return nos}
function mapaRede(){const cv=$('#mapa');if(!cv)return;const t=tela(cv);if(!t)return;const[c,w,h]=t;mpNos=mapaCalc(w,h);const rot=(D.alvos||[]).find(x=>x.nome==='Roteador'),net=(D.alvos||[]).filter(x=>/^(Google DNS|Cloudflare|Site)/.test(x.nome));
const rotOk=rot&&rot.atual!=null,netOk=net.some(x=>x.atual!=null),ndev=mpNos.filter(n=>n.k==='dev'),nOn=ndev.filter(n=>n.d.online).length;
cv.setAttribute('aria-label','Mapa da rede: internet '+(netOk?'funcionando':'fora')+', roteador '+(rotOk?'respondendo':'sem resposta')+', '+nOn+' aparelhos online de '+ndev.length+'.');
$('#mpTxt').textContent=nOn+' online'+(ndev.length>nOn?' · '+(ndev.length-nOn)+' offline hoje':'');
const rotN=mpNos[1],netN=mpNos[0],ac=css('--ac'),ba=css('--bad'),wa=css('--warn'),mu=css('--mut'),ln=css('--line'),pn=css('--panel'),ink=css('--ink');
const desenha=ph=>{c.clearRect(0,0,w,h);c.lineWidth=3;
const link=(a,b,cor,vivo,fase)=>{c.strokeStyle=cor;c.globalAlpha=vivo?.55:.25;c.beginPath();c.moveTo(a.x,a.y);c.lineTo(b.x,b.y);c.stroke();c.globalAlpha=1;if(vivo&&ph!=null){const p=(ph*.35+fase)%1;c.fillStyle=cor;c.beginPath();c.arc(a.x+(b.x-a.x)*p,a.y+(b.y-a.y)*p,6,0,7);c.fill()}};
link(netN,rotN,netOk?ac:ba,netOk&&rotOk,0);ndev.forEach((n,i)=>link(rotN,n,n.d.online?(n.d.novo?wa:ac):ln,n.d.online&&rotOk,(i*.137)%1));
const no=(n,cor,rot_)=>{c.fillStyle=pn;c.strokeStyle=cor;c.lineWidth=n.k==='dev'?3:4;c.beginPath();c.arc(n.x,n.y,n.r,0,7);c.fill();c.stroke();if(rot_){c.fillStyle=ink;c.font='600 24px "Segoe UI Variable Text","Segoe UI",sans-serif';c.textAlign='center';c.textBaseline='middle';c.fillText(rot_,n.x,n.y+1)}};
no(netN,netOk?ac:ba,'');no(rotN,rotOk?ac:ba,'');
c.save();c.strokeStyle=netOk?ac:ba;c.lineWidth=3;c.beginPath();c.arc(netN.x,netN.y,netN.r*.5,0,7);c.moveTo(netN.x-netN.r*.5,netN.y);c.lineTo(netN.x+netN.r*.5,netN.y);c.stroke();c.restore();
c.save();c.strokeStyle=rotOk?ac:ba;c.lineWidth=3;c.lineCap='round';[0,-.6,.6].forEach(o=>{c.beginPath();c.moveTo(rotN.x-9+o*10,rotN.y+5);c.lineTo(rotN.x+9+o*10,rotN.y+5);c.stroke()});c.restore();
ndev.forEach(n=>{const d=n.d,cor=!d.online?mu:d.novo?wa:ac;c.globalAlpha=d.online?1:.45;no(n,cor,'');c.fillStyle=cor;c.beginPath();c.arc(n.x,n.y,n.r*.4,0,7);c.fill();if(d.novo&&d.online&&ph!=null){const k=(ph*.6)%1;c.strokeStyle=wa;c.globalAlpha=1-k;c.lineWidth=2;c.beginPath();c.arc(n.x,n.y,n.r+k*22,0,7);c.stroke()}c.globalAlpha=1});
c.fillStyle=mu;c.font='26px "Segoe UI Variable Text","Segoe UI",sans-serif';c.textAlign='left';c.textBaseline='middle';
c.fillText('Internet',netN.x+netN.r+14,netN.y);c.textAlign='center';c.textBaseline='alphabetic';c.fillText('Roteador',rotN.x,rotN.y+rotN.r+28);
if(ndev.length<=14)ndev.forEach(n=>{c.globalAlpha=n.d.online?.9:.4;c.fillText(n.nome.length>14?n.nome.slice(0,13)+'…':n.nome,n.x,n.y+n.r+28);c.globalAlpha=1})};
cancelAnimationFrame(mpRaf);desenha(null);
if(!REDUZ){let ult=0;const quadro=ts=>{if(aba!=='geral'||document.hidden||!document.body.contains(cv))return;if(ts-ult>50){ult=ts;mpT=ts/1000;desenha(mpT)}mpRaf=requestAnimationFrame(quadro)};mpRaf=requestAnimationFrame(quadro)}}
(function(){const cv=$('#mapa'),tip=$('#mpTip');const ach=e=>{const r=cv.getBoundingClientRect(),k=cv.width/r.width,x=(e.clientX-r.left)*k,y=(e.clientY-r.top)*k;return{n:mpNos.find(n=>Math.hypot(n.x-x,n.y-y)<=n.r+8),r,k,x,y}};
cv.onmousemove=e=>{const{n,r,k}=ach(e);if(!n){tip.style.opacity=0;cv.style.cursor='default';return}cv.style.cursor=n.k==='dev'?'pointer':'default';tip.textContent='';tip.append(el('b','',n.nome));if(n.k==='dev')tip.append(document.createTextNode(' · '+(n.d.ip||'')+' · '+(n.d.online?'online':'offline')+(n.d.novo?' · novo':'')));tip.style.left=Math.min(r.width-180,Math.max(4,n.x/k+14))+'px';tip.style.top=(n.y/k+14)+'px';tip.style.opacity=1};
cv.onmouseleave=()=>tip.style.opacity=0;cv.onclick=e=>{const{n}=ach(e);if(n&&n.k==='dev'){aba='aparelhos';mostrar()}}})();

function geral(){const a=D.alvos,m=a.find(x=>x.nome==='Roteador')||a[0];
if(m){trace($('#trace'),m.pontos);$('#trace').setAttribute('aria-label','Latência até '+m.nome+': '+(m.atual===null?'sem resposta':m.atual+' ms agora'));
const min=Math.round(m.pontos.length*D.ajustes.int_ping/60);$('#axL').textContent=min>=1?'há '+min+' min':'';
$('#sA').textContent=m.atual===null?'Sem resposta':m.atual+' ms';$('#sM').textContent=(m.media??'-')+' ms';$('#sP').textContent=(m.max??'-')+' ms';$('#sL').textContent=m.perda+'%'}
const gr=$('#gResumo');gr.textContent='';{const pc=D.info.pc||{},c0=el('div','card'),v0=el('div','v',pc.wifi||pc.conexao||D.rede.nome||'Sem rede');v0.style.fontSize='24px';c0.append(el('span','n','Rede em uso'),v0,el('div','mut',(pc.tipo==='Wi-Fi'?'Wi-Fi':'Cabo de rede')+(pc.ip?' · seu IP '+pc.ip:'')+(pc.gateway?' · roteador '+pc.gateway:'')));gr.append(c0)}{const v=D.vel&&D.vel.lista&&D.vel.lista[0],c1=el('div','card'),v1=el('div','v',v&&v.down!=null?v.down+' Mbps':'-'),pl=D.ajustes.plano;c1.append(el('span','n','Última velocidade'),v1,el('div','mut',v?('envio '+(v.up!=null?v.up+' Mbps':'-')+' · '+v.data.slice(5,16)+(pl&&v.down!=null?' · '+Math.round(v.down/pl*100)+'% do plano':'')):'Nenhum teste ainda'));c1.style.cursor='pointer';c1.onclick=()=>{aba='historico';mostrar()};gr.append(c1)}
{const u=D.uso&&D.uso.ok&&D.uso.dia,c2=el('div','card'),v2=el('div','v',u?fmtB(u.rx+u.tx):'-');c2.append(el('span','n','Dados usados hoje'),v2,el('div','mut',u?('baixou '+fmtB(u.rx)+' · enviou '+fmtB(u.tx)):'Medindo…'));gr.append(c2)}
{const ip=D.ferr&&D.ferr.ippub&&D.ferr.ippub.ip;if(ip){const c3=el('div','card'),v3=el('div','v',ip);v3.style.fontSize='22px';c3.append(el('span','n','IP público'),v3,el('div','mut','Como a internet enxerga a sua casa'));c3.style.cursor='pointer';c3.onclick=()=>{aba='ferramentas';mostrar()};gr.append(c3)}}
const tr=D.otim.trafego;$('#sT').textContent=tr?tr.baixa+' ↓ '+tr.envia+' ↑':'-';
const pc=D.info.pc||{},pi=$('#pcInfo');pi.textContent='';pi.append(icone('pc'));const inf=el('div','info');inf.append(el('div','n',pc.nome||'Este computador'));
const ln=[];if(pc.ip)ln.push('IP '+pc.ip);ln.push(pc.wifi?'Wi-Fi: '+pc.wifi:'Conexão por cabo ou sem Wi-Fi');inf.append(el('div','mut',ln.join(' · ')));pi.append(inf);
if(pc.sinal!=null){const w=el('div');w.style.textAlign='right';w.append(barras(pc.sinal),el('div','mut','Sinal '+(pc.sinal>=70?'bom':pc.sinal>=40?'médio':'fraco')));w.firstChild.style.marginLeft='auto';pi.append(w)}
const o=$('#outros');o.textContent='';a.filter(x=>x!==m).forEach(x=>{const c=el('div','card'),h=el('div','spread'),v=el('div','v',x.atual===null?'Sem resposta':x.atual+' ms'),cv=document.createElement('canvas');cv.className='strip';
h.append(el('span','n',x.nome),el('span','mut',(100-x.perda)+'% ok'));v.style.color=corMs(x.atual);c.append(h,v,cv,el('div','mut','média '+(x.media??'-')+' ms · pico '+(x.max??'-')+' ms'));o.append(c);batidas(cv,x.pontos)});visao91()}
let ocDias=7;
function ocorrUI(){const o=D.ocorr;if(!o)return;const r=o['r'+ocDias]||o.r7;
[1,7,30].forEach(d=>$('#ocP'+d).setAttribute('aria-pressed',String(d===ocDias)));
const V=$('#ocVer');V.textContent='';const t=el('div','n',r.texto);t.style.fontSize='17px';t.style.color=css(!r.quedas&&!r.lentidoes?'--ac':r.principal==='operadora'||r.principal==='roteador'?'--warn':'--mut');V.append(t);
V.append(el('div','mut','Tempo total sem internet: '+(r.minutos?r.minutos+' min':'nenhum')+'.'));
const P=$('#ocPor');P.textContent='';[['operadora','Operadora','Depois do roteador: linha, modem ou operadora.'],['roteador','Roteador','Dentro de casa: roteador, cabo ou Wi-Fi.'],['wifi','Wi-Fi do computador','Sinal fraco neste computador.'],['dns','DNS','Nomes de sites não abriam.']].forEach(([k,n,d])=>{const x=r.por[k],c=el('div','card'),v=el('div','v',String(x.n));v.style.color=css(x.n?'--warn':'--ac');c.append(el('div','n',n),v,el('div','mut',x.n?x.n===1?'1 queda, '+x.min+' min fora':x.n+' quedas, '+x.min+' min fora':'Nenhuma queda'),el('div','mut',d));P.append(c)});
const A=$('#ocAgora');A.textContent='';const g=D.diag&&D.diag.res;if(g){const q=el('div','n',g.causa);q.style.color=css({ok:'--ac',aviso:'--warn',ruim:'--bad'}[g.nivel]);A.append(q);g.detalhes.forEach(x=>A.append(el('div','mut',x)));g.acoes.forEach(x=>A.append(el('div','mut','• '+x)));A.append(el('div','mut','Medido às '+String(g.quando||'').slice(11,16)+'.'))}else A.append(el('div','mut','Ainda não foi feito. Clique em "Descobrir agora".'));
const f=$('#ocFiltro').value,L=$('#ocLista');L.textContent='';const lim=new Date(Date.now()-ocDias*864e5);
const its=o.itens.filter(i=>new Date(i.inicio.replace(' ','T'))>=lim&&(!f||(f==='lentidao'?i.kind==='lentidao':i.kind==='queda'&&i.quem===f)));
if(!its.length)L.append(el('div','vazio',o.itens.length?'Nada neste período com esse filtro.':'Nenhuma queda ou lentidão registrada ainda. Se acontecer, aparece aqui com o motivo.'));
const COR={operadora:'#ffe0d6;color:#8a2b0f',roteador:'#fff3d6;color:#7a4b00',wifi:'#e6ecff;color:#233a7a',dns:'#efe3ff;color:#4a2a7a',voce:'#e8eeea;color:#33423a',pc:'#e8eeea;color:#33423a'};
its.forEach(i=>{const c=el('div','card oc'),h=el('div','spread'),b=el('b','',(i.kind==='lentidao'?'Lentidão':'Queda')+(i.aberta?' em andamento':' de '+i.dur)),tg=el('span','tag',i.rotulo);tg.style.cssText='background:'+COR[i.quem];tg.title='Certeza: '+i.certeza;
h.append(b,tg);c.append(h,el('div','mut',i.inicio.slice(8,10)+'/'+i.inicio.slice(5,7)+' às '+i.inicio.slice(11,16)+(i.fim?' até '+i.fim.slice(11,16):'')+' · certeza '+i.certeza));
c.append(el('div','',i.resumo));const dt=document.createElement('details');dt.append(el('summary','','Ver detalhes'),el('div','mut',i.porque));
if(i.falhou.length)dt.append(el('div','mut','Não responderam: '+i.falhou.join(', ')+'.'));if(i.ok.length)dt.append(el('div','mut','Responderam: '+i.ok.join(', ')+'.'));if(i.conexao)dt.append(el('div','mut','Conexão do computador: '+i.conexao+(i.sinal!=null?' (sinal '+i.sinal+'%)':'')+'.'));c.append(dt);L.append(c)})}
[1,7,30].forEach(d=>{$('#ocP'+d).onclick=()=>{ocDias=d;D&&ocorrUI()}});
$('#ocFiltro').onchange=()=>D&&ocorrUI();
$('#ocRodar').onclick=()=>{const b=$('#ocRodar');b.disabled=true;post('/api/diag-rodar').then(()=>{ciclo();aviso('Diagnóstico feito.')}).finally(()=>{b.disabled=false})};
function diagnostico(){const g=D.diag;if(!g)return;const n=g.nota;$('#dgNota').textContent=n.nota==null?'-':n.nota;$('#dgNota').style.color=css(n.nota>=70?'--ac':n.nota>=50?'--warn':'--bad');$('#dgTxt').textContent=n.nota==null?'Medindo…':'Saúde da rede: '+n.texto;$('#dgBar').style.width=(n.nota||0)+'%';
$('#dgDisp').textContent='Online '+g.disp.h24.pct+'% nas últimas 24 h ('+g.disp.h24.quedas+' queda(s), '+g.disp.h24.minutos_fora+' min fora) · '+g.disp.d7.pct+'% em 7 dias.';
const P=$('#dgPartes');P.textContent='';n.partes.forEach(p=>{const c=el('div','card parte p-'+(p.pts>=70?'ok':p.pts>=50?'atencao':'ruim')),h=el('div','spread'),v=el('div','v',String(p.pts));v.style.color=css(p.pts>=70?'--ac':p.pts>=50?'--warn':'--bad');h.append(el('span','n',p.nome));c.append(h,v,el('div','mut',p.txt));P.append(c)});
const R=$('#dgRes');R.textContent='';if(g.res){const t=el('div','n',g.res.causa);t.style.color=css({ok:'--ac',aviso:'--warn',ruim:'--bad'}[g.res.nivel]);R.append(t);g.res.detalhes.forEach(x=>R.append(el('div','mut',x)));if(g.res.acoes.length){const u=el('ul','mut');u.style.cssText='padding-left:20px;margin-top:8px';g.res.acoes.forEach(x=>u.append(el('li','',x)));R.append(u)}R.append(el('div','mut','Diagnóstico das '+g.res.quando.slice(11,16)+'.'))}
const H=$('#dgHoras');H.textContent='';if(g.horas){const mx=Math.max(1,...g.horas.horas.map(x=>x.ms||0));const w=el('div');w.style.cssText='display:flex;align-items:flex-end;gap:3px;height:90px';g.horas.horas.forEach(x=>{const b=el('div');const hh=x.ms==null?2:Math.max(4,Math.round(86*x.ms/mx));b.style.cssText='flex:1;border-radius:3px 3px 0 0;height:'+hh+'px;background:'+css(x.h===g.horas.pior?'--bad':x.h===g.horas.melhor?'--ac':'--info');b.title=x.h+'h: '+(x.ms==null?'sem dados':x.ms+' ms, '+(x.perda||0)+'% de perda');w.append(b)});H.append(w);const e=el('div','axis');[0,6,12,18,23].forEach(h=>e.append(el('span','',h+'h')));H.append(e);
$('#dgHorasTxt').textContent=g.horas.melhor==null?'Ainda sem dados suficientes: deixe a Sentinela aberta por algumas horas.':'Melhor horário: '+g.horas.melhor+'h'+(g.horas.pior!=null?' · pior horário: '+g.horas.pior+'h':'')+'.'}else $('#dgHorasTxt').textContent=rodando('horas')?'Calculando…':'';
const AT=$('#dgApps');AT.textContent='';$('#dgAppsT').hidden=!g.apps;if(g.apps)(g.apps.lista.length?g.apps.lista:[{nome:'Nenhum programa com conexão aberta agora.',conexoes:''}]).forEach(x=>linha(AT,[x.nome,x.conexoes]));
const RT=$('#dgRota');RT.textContent='';const r=g.rota;$('#dgRotaT').hidden=!(r&&r.hops.length);$('#dgRotaTxt').textContent=r?(r.erro||('Rota até '+r.host+': '+r.hops.length+' saltos. '+rotaDica(r.hops))):(rodando('rota')?'Traçando… leva até um minuto.':'');
if(r)r.hops.forEach(x=>linha(RT,[x.n+(x.n===1?' (roteador)':''),x.ip||'sem resposta',x.ms==null?'-':x.ms+' ms']));
pingUI(g);autoUI(g);botao($('#dgHorasBtn'),'horas','Atualizar','Calculando…');botao($('#dgAppsBtn'),'apps','Ver agora','Lendo…');botao($('#dgRotaBtn'),'rota','Traçar rota','Traçando…')}
function pingUI(g){const p=g.ping,S=$('#pgStats'),C=$('#pgStrip');botao($('#pgBtn'),'ping','Testar ping','Testando…');S.hidden=C.hidden=!p||!!p.erro||!(p.amostras&&p.amostras.length);
if(!p){$('#pgTxt').textContent=rodando('ping')?'Testando…':'';return}
if(p.erro){$('#pgTxt').textContent=p.erro;return}
const f=x=>x==null?'-':x+' ms';$('#pgMin').textContent=f(p.min);$('#pgMed').textContent=f(p.med);$('#pgMax').textContent=f(p.max);$('#pgJit').textContent=f(p.jitter);$('#pgPerda').textContent=p.perda+'%';
$('#pgTxt').textContent=(p.rodando?'Testando… '+p.enviados+' de '+p.total+'. ':'Pronto. ')+'Destino: '+p.host+'. '+(p.med==null?'Sem resposta.':p.med<=20?'Resposta ótima.':p.med<=60?'Resposta boa.':p.med<=120?'Resposta regular.':'Resposta lenta.');if(!C.hidden)batidas(C,p.amostras)}
function autoUI(g){const a=g.auto,L=$('#auLista');L.textContent='';botao($('#auBtn'),'autoteste','Verificar tudo','Verificando…');
if(!a){$('#auTxt').textContent=rodando('autoteste')?'Verificando…':'';return}
a.itens.forEach(x=>{const d=el('div','spread'),l=el('span','',(x.ok===true?'✓ ':x.ok===false?'✗ ':'• ')+x.nome),r=el('span','mut',x.detalhe);l.style.color=css(x.ok===true?'--ac':x.ok===false?'--bad':'--mut');d.append(l,r);L.append(d)});$('#auTxt').textContent=a.resumo+' (verificado às '+a.quando.slice(11,16)+')'}
function rotaDica(h){let m=0,i=-1;for(let k=1;k<h.length;k++){const a=h[k].ms,b=h[k-1].ms;if(a!=null&&b!=null&&a-b>m){m=a-b;i=k}}return m>=40?'Maior salto: +'+m+' ms no ponto '+h[i].n+'.':'Nenhum salto grande.'}
function abrirDiag(){if(!D.diag.horas&&!rodando('horas'))post('/api/horas');if(!D.diag.res)post('/api/diag-rodar').then(ciclo)}
const fmtB=n=>n>=1073741824?(n/1073741824).toFixed(1)+' GB':n>=1048576?Math.round(n/1048576)+' MB':n>=1024?Math.round(n/1024)+' KB':n+' B';
const lxSel={};
function lixo(){const m=D.manut.lixo,T=$('#lxLista');T.textContent='';botao($('#lxAnalisar'),'lixo','Analisar de novo','Analisando…');
const dk=m&&m.disco;if(dk){const uso=Math.round(100*(dk.total-dk.livre)/dk.total);$('#lxBar').style.width=uso+'%';$('#lxBar').style.background=css(uso>=92?'--bad':uso>=85?'--warn':'--ac');$('#lxLivre').textContent=fmtB(dk.livre)+' livres de '+fmtB(dk.total)+' ('+uso+'% em uso)'}else $('#lxLivre').textContent='';
$('#lxT').hidden=!m;if(!m){$('#lxTxt').textContent=rodando('lixo')?'Analisando…':'';$('#lxLimpar').hidden=true;return}
let tot=0;m.itens.forEach(x=>{if(!(x.id in lxSel))lxSel[x.id]=!x.irreversivel;const tr=el('tr'),c=document.createElement('input');c.type='checkbox';c.checked=lxSel[x.id];c.setAttribute('aria-label',x.nome);c.onchange=()=>{lxSel[x.id]=c.checked;lixo()};
const t1=el('td');t1.append(c);const t2=el('td');t2.append(el('div','n',x.nome),el('div','mut',x.desc+(x.irreversivel?' Vem desmarcada por segurança.':'')));tr.append(t1,t2,el('td','',x.arquivos?fmtB(x.bytes)+' ('+x.arquivos+' arquivos)':'nada para limpar'));T.append(tr);if(lxSel[x.id])tot+=x.bytes});
const r=m.resultado;$('#lxTxt').textContent=r?'Última limpeza: '+fmtB(r.bytes)+' liberados'+(r.ignorados?' ('+r.ignorados+' arquivos em uso foram pulados)':'')+'.':'Selecionado: '+fmtB(tot)+'.';
const b=$('#lxLimpar');b.hidden=false;b.disabled=!tot||rodando('lixo');b.textContent='Limpar selecionados ('+fmtB(tot)+')'}
let lxConf=0;
function eventosUI(){const E=D.manut.eventos,R=$('#evRes'),O=$('#evOutros');R.textContent='';O.textContent='';$('#evOutrosD').hidden=true;botao($('#evBtn'),'eventos','Ler agora','Lendo…');
if(!E){R.append(el('div','mut',rodando('eventos')?'Lendo o Visualizador de Eventos…':'Ainda não lido. Clique em Ler agora.'));return}
if(E.erro){R.append(el('div','mut',E.erro));return}
if(!E.achados.length)R.append(el('div','mut','Nenhum problema importante nos últimos 7 dias ('+E.total+' erros comuns do Windows, sem relevância).'));
E.achados.forEach(a=>{const d=el('div','card sg n-'+a.nivel),t=el('div','n',a.titulo+' · '+a.n+'x'),x=el('div','mut',a.texto+(a.ultimo?' (último: '+a.ultimo.slice(5,16)+')':''));d.append(t,x);R.append(d)});
if(E.outros&&E.outros.length){$('#evOutrosD').hidden=false;E.outros.forEach(a=>O.append(el('div','mut',a.n+'x · '+a.titulo+': '+a.texto)))}
R.append(el('div','mut','Lido em '+E.quando.slice(5,16)+(E.parcial?' (uma das listas não pôde ser lida)':'')+'.'))}
function pcInicio(){const P=D.manut.pc,R=$('#pcRes');R.textContent='';botao($('#pcBtn'),'pcsaude','Verificar agora','Verificando…');
if(!P){R.append(el('div','mut',rodando('pcsaude')?'Verificando…':'Ainda não verificado.'))}else if(P.erro){R.append(el('div','mut',P.erro))}else{
const l=(t,v)=>{const d=el('div','spread');d.append(el('span','mut',t),el('b','',v));return d};
const uso=P.ram_total?Math.round(100*(P.ram_total-P.ram_livre)/P.ram_total):null;
if(uso!=null)R.append(l('Memória em uso',uso+'% ('+fmtB(P.ram_total-P.ram_livre)+' de '+fmtB(P.ram_total)+')'));
if(P.cpu!=null)R.append(l('Processador agora',P.cpu+'%'));
P.discos.forEach(d=>R.append(l('Disco '+d.letra,fmtB(d.livre)+' livres de '+fmtB(d.total))));
if(P.dias_ligado!=null)R.append(l('Ligado há',P.dias_ligado===0?'menos de 1 dia':P.dias_ligado+' dia(s)'));
P.achados.forEach(a=>{const d=el('div','dica',a.titulo+': '+a.texto);d.style.color=css({ruim:'--bad',aviso:'--warn'}[a.nivel]||'--mut');R.append(d)})}
const TT=$('#pcTop');TT.textContent='';$('#pcTopT').hidden=!(P&&P.top&&P.top.length);if(P&&P.top)P.top.forEach(x=>linha(TT,[x.nome,x.mb+' MB']));
const I=D.manut.inicio,IL=$('#inLista');IL.textContent='';$('#inT').hidden=!(I&&I.lista.length);botao($('#inBtn'),'inicio','Atualizar lista','Lendo…');
$('#inTxt').textContent=!I?(rodando('inicio')?'Lendo…':'Ainda não verificado.'):(I.lista.length?I.lista.filter(x=>x.ativo).length+' programa(s) abrem sozinhos com o Windows.':'Nenhum programa de inicialização encontrado nesta lista.');
if(I)I.lista.forEach(x=>{const tr=el('tr'),n=el('td','',x.nome+(x.ativo?'':' (desativado)')),c=el('td','mut',x.comando),a=el('td');c.style.cssText='max-width:380px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap';c.title=x.comando;
if(x.origem==='usuario'){const b=el('button','btn sec',x.ativo?'Desativar':'Reativar');b.disabled=rodando('inicio');b.onclick=()=>post('/api/inicio-alternar',{nome:x.nome,ativar:!x.ativo}).then(()=>{aviso(x.ativo?'Desativando…':'Reativando…');setTimeout(ciclo,800);setTimeout(ciclo,2500)});a.append(b)}else a.append(el('span','mut','precisa de administrador'));tr.append(n,c,a);IL.append(tr)})}
function dadosUso(){const d=D.manut.dados;$('#duH').textContent=fmtB(d.hoje[0])+' ↓ '+fmtB(d.hoje[1])+' ↑';$('#du7').textContent=fmtB(d.sete[0])+' ↓ '+fmtB(d.sete[1])+' ↑';$('#duM').textContent=fmtB(d.mes[0])+' ↓ '+fmtB(d.mes[1])+' ↑';
const G=$('#duGraf');G.textContent='';const mx=Math.max(1,...d.dias.map(x=>x.baixou));const w=el('div');w.style.cssText='display:flex;align-items:flex-end;gap:5px;height:90px';
d.dias.forEach(x=>{const b=el('div');b.style.cssText='flex:1;border-radius:3px 3px 0 0;background:'+css('--info')+';height:'+Math.max(3,Math.round(86*x.baixou/mx))+'px';b.title=x.dia.slice(5)+': '+fmtB(x.baixou)+' baixados, '+fmtB(x.enviou)+' enviados';w.append(b)});G.append(w);
const e=el('div','axis');[d.dias[0],d.dias[6],d.dias[13]].forEach(x=>e.append(el('span','',x.dia.slice(8)+'/'+x.dia.slice(5,7))));G.append(e);$('#duTxt').textContent='Últimos 14 dias (barras = baixado por dia).'}
function spark(h){const n=h.filter(x=>x!=null);if(n.length<3)return null;const w=160,ht=28,mx=Math.max(...n,1),s=document.createElementNS('http://www.w3.org/2000/svg','svg');s.setAttribute('viewBox','0 0 '+w+' '+ht);s.setAttribute('width',w);s.setAttribute('height',ht);s.setAttribute('role','img');s.setAttribute('aria-label','Tempo de resposta das últimas medições, de '+Math.min(...n)+' a '+Math.max(...n)+' ms');const pl=document.createElementNS('http://www.w3.org/2000/svg','polyline');pl.setAttribute('fill','none');pl.setAttribute('stroke',css('--ac'));pl.setAttribute('stroke-width','1.8');pl.setAttribute('points',h.map((x,i)=>x==null?null:(i*w/Math.max(1,h.length-1)).toFixed(1)+','+(ht-2-(x/mx)*(ht-4)).toFixed(1)).filter(Boolean).join(' '));s.append(pl);s.style.alignSelf='flex-start';return s}
let rcMsg='',verMais=true,abaAp='resumo',focoAp=null,modoAp='lista';try{modoAp=localStorage.getItem('ap_modo')==='cartoes'?'cartoes':'lista'}catch(e){}
function aparelhos(){const i=D.info,ds=Object.entries(D.disp),nov=ds.filter(([k,v])=>v.novo).length,av=$('#aviso');av.hidden=!nov;av.textContent=nov?(nov===1?'Um aparelho novo entrou na sua rede. Se não for seu, troque a senha do Wi-Fi.':nov+' aparelhos novos entraram na sua rede. Se algum não for seu, troque a senha do Wi-Fi.'):'';
$('#dinfo').textContent=ds.filter(([k,v])=>v.online).length+' online agora'+((n=>n?' · '+n+' para confirmar o tipo':'')(ds.filter(([k,v])=>!v.meu&&k!=='este-pc'&&!v.tipo_manual&&v.tipo_conf==='baixa').length))+((n=>n?' · '+n+' com problema (instável ou lento)':'')(ds.filter(([k,v])=>v.online&&v.sit&&(v.sit[2]==='instavel'||v.sit[2]==='lento')).length))+((n=>D.inv||ds.some(([k,v])=>v.conf)?' · '+n+' desconhecido(s)':'')(ds.filter(([k,v])=>!v.conf&&!v.meu&&k!=='este-pc').length))+(i.escaneando?' · procurando…':i.scan?' · última busca '+i.scan.slice(11,16):'')+(i.rede?'':' · busca desativada (rede não privada)');
const busca=$('#dBusca').value.trim().toLowerCase(),fil=$('#dFiltro').value;
const gs=[...new Set(ds.map(([m,v])=>v.grupo).filter(Boolean))].sort((a,b)=>a.localeCompare(b,'pt-BR')),gsel=$('#dGrupo'),gk=gs.join('|');
if(gsel.dataset.k!==gk){const gv=gsel.value;gsel.textContent='';gsel.append(new Option('Todos os grupos',''));gs.forEach(g=>gsel.append(new Option(g,g)));gsel.append(new Option('Sem grupo','__sem'));gsel.value=[...gsel.options].some(o=>o.value===gv)?gv:'';gsel.dataset.k=gk;
const dl=$('#dlGrupos');dl.textContent='';gs.forEach(g=>{const o=document.createElement('option');o.value=g;dl.append(o)})}
gsel.hidden=!gs.length;const gr=gsel.value;
usoUI();invUI(ds);
{const cs=ds.filter(([m,v])=>!v.meu&&m!=='este-pc'),ok=cs.filter(([m,v])=>v.conf).length,pc=cs.length?Math.round(100*ok/cs.length):0;$('#chkBox').hidden=!cs.length;
$('#chkT').textContent=ok+' de '+cs.length+' aparelhos conferidos';$('#chkFill').style.width=pc+'%';$('#chkBarra').setAttribute('aria-valuenow',pc);
$('#chkD').textContent=ok===cs.length?'Tudo conferido: se aparecer um aparelho novo, você será avisado.':'Faltam '+(cs.length-ok)+'. Marque a caixa dos que você reconhece; os outros merecem atenção.';$('#chkFalta').hidden=ok===cs.length}
const L=$('#lista');L.textContent='';L.className=modoAp==='lista'?'grid lm':'grid';$('#vmLista').setAttribute('aria-pressed',String(modoAp==='lista'));$('#vmCards').setAttribute('aria-pressed',String(modoAp!=='lista'));if(!ds.length)L.append(el('div','vazio',D.rede.varrer?'Procurando aparelhos… leva cerca de 20 segundos.':'A busca de aparelhos está desligada nesta rede. Autorize pelo aviso no topo se a rede for sua.'));
const vis=ds.filter(([m,v])=>{if(fil==='online'&&!v.online)return false;if(fil==='novo'&&!v.novo)return false;if((fil==='desc'||fil==='falta')&&(v.conf||v.meu||m==='este-pc'))return false;if(fil==='conf'&&!v.conf)return false;if(fil==='vig'&&!v.vigiar)return false;if(gr&&(gr==='__sem'?v.grupo:v.grupo!==gr))return false;if(!busca)return true;
return [v.nome,v.host,v.nb,v.mdns,v.upnp_nome,v.modelo,v.fab,v.upnp_fab,v.ip,m,v.grupo,nomeTipo(v,i)].join(' ').toLowerCase().includes(busca)});
if(ds.length&&!vis.length)L.append(el('div','vazio','Nenhum aparelho encontrado com esse filtro.'));
vis.sort((a,b)=>(b[1].novo-a[1].novo)||((b[1].meu?1:0)-(a[1].meu?1:0))||((b[1].online?1:0)-(a[1].online?1:0))||a[1].ip.localeCompare(b[1].ip,undefined,{numeric:true}));
{const R=abaAp==='resumo';$('#apTabRes').setAttribute('aria-pressed',String(R));$('#apTabDet').setAttribute('aria-pressed',String(!R));
['#vmGrp','#usoPc','#invBar','#invAjuda','#btnReid','#btnRot'].forEach(q=>{const e=$(q);if(e){if(R)e.hidden=true;else if(q!=='#usoPc')e.hidden=false}});if(R){usoUI();$('#usoPc').hidden=true}
if(R){L.className='rs';vis.forEach(([mac,v])=>resumoLinha(L,mac,v,i));return}}
vis.forEach(([mac,v])=>{
const c=el('div','card dev'+(v.novo?' novo':'')+(focoAp===mac?' foco':'')),top=el('div','top'),a=icone(tipo(v,i)),inp=el('input');a.style.background=matiz(mac);
inp.value=v.nome;inp.placeholder=v.nb||v.mdns||v.upnp_nome||v.host||'Dar um nome';inp.setAttribute('aria-label','Nome do aparelho '+v.ip);inp.onfocus=()=>editando=true;
inp.onblur=async()=>{editando=false;await post('/api/nome',{mac,nome:inp.value});aviso('Nome salvo.')};inp.onkeydown=e=>{if(e.key==='Enter')inp.blur()};top.append(a,inp);
if(!v.meu&&mac!=='este-pc'){const kl=el('label','cfm'),kc=document.createElement('input');kc.type='checkbox';kc.checked=!!v.conf;kc.setAttribute('aria-label','Conferido: reconheço este aparelho ('+(v.nome||v.ip)+')');kl.title='Marque se você reconhece este aparelho como seu';
kc.onchange=async()=>{await post('/api/conf',{mac,conf:kc.checked});aviso(kc.checked?'Conferido.':'Desmarcado.');ciclo()};kl.append(kc);top.prepend(kl)}
c.append(top);
const tg=el('div','tags'),tt=el('span','tag'+(v.meu?' me':''),v.meu?'Este computador':nomeTipo(v,i));if(v.tipo_motivo)tt.title='Como descobri: '+v.tipo_motivo;tg.append(tt);
const fab=v.fab||v.upnp_fab;if(fab)tg.append(el('span','tag',fab));
if(v.conf){const q=el('span','tag','Confiável');q.style.cssText='background:#d9f3ea;color:#0b5a43';tg.append(q)}else if(D.inv&&!v.meu&&mac!=='este-pc'){const q=el('span','tag','Desconhecido');q.style.cssText='background:#fff3d6;color:#7a4b00';q.title='Você ainda não marcou este aparelho como confiável.';tg.append(q)}
if(v.grupo)tg.append(el('span','tag','Grupo: '+v.grupo));if(v.vigiar)tg.append(el('span','tag','Vigiado'));
if(v.macs_antigos&&v.macs_antigos.length){const r=el('span','tag','Reconhecido');r.title='Este aparelho usa endereço Wi-Fi privado e trocou de endereço. Reconheci pelo nome de rede e mantive o histórico.';tg.append(r)}
const sit=v.sit||['info','',''];if(sit[2]==='instavel'||sit[2]==='lento'){const q0=el('span','tag',sit[2]==='instavel'?'Instável':'Lento');q0.style.cssText='background:#ffe0d6;color:#8a2b0f';q0.title=sit[1];tg.append(q0)}
const dub=!v.meu&&mac!=='este-pc'&&!v.tipo_manual&&v.tipo_conf==='baixa';if(dub){const q=el('span','tag','Confirme o tipo');q.style.cssText='background:#fff3d6;color:#7a4b00';q.title='Não tenho certeza do que é este aparelho ('+(v.tipo_motivo||'sem dados')+'). Escolha o tipo na lista abaixo.';tg.append(q)}if(v.modelo)tg.append(el('span','tag',v.modelo));
if(privado(mac)){const p=el('span','tag','Endereço privado');p.title='Este aparelho usa um endereço Wi-Fi privado, que pode mudar. Por isso ele pode aparecer como novo mais de uma vez, e o fabricante não dá para saber.';tg.append(p)}
c.append(tg);
const ch=el('div','chip'),dt=el('i');dt.style.background=v.online?css('--ac'):css('--mut');ch.append(dt,el('span','',v.online?'Online':'Offline'));
c.append(el('div','mut',v.ip+(mac==='este-pc'?'':' · '+mac)),ch);
const det=el('div','det'),nomes=[...new Set([v.host,v.nb,v.mdns,v.upnp_nome].filter(Boolean))];if(sit[1])det.append(el('div','mut','O que está acontecendo: '+sit[1]));const sp=spark(v.lat_hist||[]);if(sp)det.append(sp);if(!v.meu)det.append(el('div','mut','Certeza da identificação: '+({alta:'alta',media:'média',baixa:'baixa'})[v.tipo_conf||'baixa']+(v.tipo_motivo?' ('+v.tipo_motivo+')':'')));if(nomes.length)det.append(el('div','mut','Nome na rede: '+nomes.join(' · ')));
if(v.web)det.append(el('div','mut','Página web do aparelho: '+v.web));
if(v.portas&&v.portas.length){const pt=el('div','tags');v.portas.forEach(p=>pt.append(el('span','tag'+([23,21,5900,5555].includes(p)?' risco':''),((D.portas||{})[p]||'Porta')+' '+p)));det.append(pt)}
det.append(el('div','mut','Primeira vez: '+v.primeira.slice(5,16)));
if(!v.meu&&mac!=='este-pc'){const bx=el('div','row');bx.style.cssText='flex-wrap:wrap;margin-top:6px';
const bc=el('button','btn sec',v.conf?'Tirar de confiáveis':'Marcar como confiável');bc.onclick=async()=>{await post('/api/conf',{mac,conf:!v.conf});aviso(v.conf?'Removido dos confiáveis.':'Marcado como confiável.');ciclo()};
const gi=el('input');gi.setAttribute('list','dlGrupos');gi.maxLength=24;gi.placeholder='Grupo (ex.: Impressoras)';gi.value=v.grupo||'';gi.setAttribute('aria-label','Grupo de '+(v.nome||v.ip));gi.onfocus=()=>editando=true;
gi.onblur=async()=>{editando=false;if(gi.value.trim()!==(v.grupo||'')){await post('/api/grupo',{mac,grupo:gi.value});aviso('Grupo salvo.');ciclo()}};gi.onkeydown=e=>{if(e.key==='Enter')gi.blur()};
const vl=el('label','chk'),vc=document.createElement('input'),vm=document.createElement('input');vc.type='checkbox';vc.checked=!!v.vigiar;vm.type='number';vm.min=1;vm.max=1440;vm.className='num';vm.value=v.vigia_min||10;vm.setAttribute('aria-label','Minutos fora da rede');vc.setAttribute('aria-label','Avisar se sumir da rede');
const salv=async()=>{const r=await post('/api/vigiar',{mac,vigiar:vc.checked,min:parseInt(vm.value||'10',10)});aviso(r.ok?(vc.checked?'Vou avisar se sumir por '+vm.value+' min.':'Aviso desligado.'):(r.erro||'Não consegui salvar.'));ciclo()};vc.onchange=salv;vm.onchange=()=>{if(vc.checked)salv()};
vl.append(vc,document.createTextNode(' Avisar se sumir da rede por '),vm,document.createTextNode(' min'));bx.append(bc,gi,vl);det.append(bx)}
if(v.linha&&v.linha.length){const tl=el('div','tlin');tl.style.cssText='margin-top:8px;padding-top:6px;border-top:1px solid var(--line)';tl.append(el('div','n','Linha do tempo'));v.linha.forEach(x=>tl.append(el('div','mut',x.t+' · '+x.txt)));det.append(tl)}
const ac=el('div','acts'),ac2=el('div','acts');
if(!v.meu&&mac!=='este-pc'){const sel=el('select');sel.setAttribute('aria-label','Tipo do aparelho');sel.append(new Option(dub?'Qual é este aparelho?':'Tipo: automático',''));Object.entries(D.tipos).forEach(([k,n])=>sel.append(new Option(n,k)));sel.value=v.tipo_manual||'';
sel.onfocus=()=>editando=true;sel.onblur=()=>editando=false;sel.onchange=async()=>{const r=await post('/api/tipo',{mac,tipo:sel.value});editando=false;aviso(r&&r.mudou?'Tipo salvo. Reconheci mais '+r.mudou+' aparelho(s) parecido(s).':'Tipo salvo.');ciclo()};(dub?c:det).append(sel);
const cp=el('button','btn sec','Copiar endereço');cp.onclick=()=>navigator.clipboard.writeText(mac).then(()=>aviso('Endereço copiado.'),()=>aviso('Não consegui copiar.'));ac2.append(cp)}
if(!v.meu&&mac!=='este-pc'){const bl=el('button','btn sec',v.intruso?'Parar de vigiar':'Bloquear este aparelho');bl.onclick=async()=>{if(v.intruso){await post('/api/intruso',{mac,marcado:false});aviso('Deixei de vigiar.');ciclo()}else{guiaMac=mac;aparelhos()}};ac2.append(bl)}
if(v.intruso)tg.append(el('span','tag risco',v.online?'Intruso: ainda conectado!':'Intruso: bloqueado, vigiando'));
if(v.novo){const b=el('button','btn','É meu aparelho');b.onclick=async()=>{await post('/api/nome',{mac,nome:v.nome});aviso('Aparelho confirmado.');ciclo()};ac.append(b)}
if(ac.children.length)c.append(ac);if(ac2.children.length)det.append(ac2);det.hidden=false;c.dataset.mac=mac;c.append(det);if(guiaMac===mac){c.style.gridColumn='1/-1';c.append(guia(mac,v))}L.append(c)});if(focoAp){const x=L.querySelector('[data-mac="'+focoAp.replace(/"/g,'')+'"]');focoAp=null;if(x)x.scrollIntoView({block:'center'})}}
$('#chkFalta').onclick=()=>{$('#dFiltro').value='falta';D&&aparelhos()};
$('#dBusca').oninput=$('#dFiltro').onchange=$('#dGrupo').onchange=()=>D&&aparelhos();
$('#dGrupo').onfocus=()=>{editando=true};$('#dGrupo').onblur=()=>{editando=false};
function resumoLinha(L,mac,v,i){const c=el('div','card rsr'+(v.novo?' novo':''));c.tabIndex=0;c.setAttribute('role','button');
const nome=v.nome||v.nb||v.mdns||v.upnp_nome||v.host||'Sem nome';c.setAttribute('aria-label',nome+', '+v.ip+'. Ver detalhes');
const k=el('span');if(!v.meu&&mac!=='este-pc'){const kl=el('label','cfm'),kc=document.createElement('input');kc.type='checkbox';kc.checked=!!v.conf;kc.setAttribute('aria-label','Conferido: reconheço este aparelho ('+nome+')');kl.title='Marque se você reconhece este aparelho como seu';kl.onclick=e=>e.stopPropagation();
kc.onchange=async()=>{await post('/api/conf',{mac,conf:kc.checked});aviso(kc.checked?'Conferido.':'Desmarcado.');ciclo()};kl.append(kc);k.append(kl)}
const a=icone(tipo(v,i));a.style.background=matiz(mac);
const n=el('div','rn',nome);n.title=nome;
const ip=el('span','mut',v.ip),tp=el('span','',v.meu?'Este computador':nomeTipo(v,i));
const ex=el('div','rx'),ch=el('span','chip'),dt=el('i');dt.style.background=v.online?css('--ac'):css('--mut');ch.append(dt,el('span','',v.online?'Online':'Offline'));ex.append(ch);
const sit=v.sit||['info','',''];
if(v.novo)ex.append(el('span','tag','Novo'));if(v.intruso)ex.append(el('span','tag risco','Intruso'));
if(sit[2]==='instavel'||sit[2]==='lento'){const q=el('span','tag',sit[2]==='instavel'?'Instável':'Lento');q.style.cssText='background:#ffe0d6;color:#8a2b0f';q.title=sit[1];ex.append(q)}
if(!v.meu&&mac!=='este-pc'&&!v.tipo_manual&&v.tipo_conf==='baixa'){const q=el('span','tag','Confirme o tipo');q.style.cssText='background:#fff3d6;color:#7a4b00';ex.append(q)}
c.append(k,a,n,ip,tp,ex);
const abrir=()=>{abaAp='detalhes';focoAp=mac;D&&aparelhos()};c.onclick=abrir;c.onkeydown=e=>{if(e.target===c&&(e.key==='Enter'||e.key===' ')){e.preventDefault();abrir()}};L.append(c)}
$('#apTabRes').onclick=()=>{abaAp='resumo';guiaMac=null;D&&aparelhos()};
$('#apTabDet').onclick=()=>{abaAp='detalhes';D&&aparelhos()};
function invUI(ds){const b=$('#invModo');b.textContent='Modo inventário: '+(D.inv?'ligado':'desligado');b.setAttribute('aria-pressed',String(!!D.inv));
$('#invAjuda').textContent=D.inv?'Modo inventário ligado: você é avisado (Telegram e Windows) quando entra na rede um aparelho que não está marcado como confiável. Marque os seus aparelhos (ou use "Marcar todos como confiáveis") para o aviso valer só para quem é desconhecido.':'Modo inventário desligado. Ligue para ser avisado quando entrar um aparelho que você não marcou como confiável.'}
function usoUI(){const u=D.uso,c=$('#usoPc');if(!u||!u.ok){c.hidden=true;return}c.hidden=false;c.textContent='';const h=u.hist||[],ult=h.length?h[h.length-1]:[0,0];
const fB=b=>b>=1e9?(b/1e9).toFixed(2)+' GB':b>=1e6?(b/1e6).toFixed(1)+' MB':Math.round(b/1e3)+' KB',fV=b=>(b*8/1e6).toFixed(b*8/1e6<10?2:1)+' Mbps';
c.append(el('b','','Internet usada por este computador'));c.append(el('div','mut','Agora: ↓ '+fV(ult[0])+' · ↑ '+fV(ult[1])+'   |   Hoje: ↓ '+fB(u.dia.rx)+' · ↑ '+fB(u.dia.tx)+'   |   Maior velocidade de hoje: ↓ '+fV(u.dia.pico_rx)+' · ↑ '+fV(u.dia.pico_tx)));
try{const sp=spark(h.map(x=>x[0]));if(sp)c.append(sp)}catch(e){}
c.append(el('div','mut','O painel só consegue medir o que passa por este computador. O consumo de cada aparelho da rede só aparece na página de tráfego do roteador (botão "Abrir painel do roteador"), se o seu modelo tiver essa função.'))}
const CAB=['Nome','Tipo','Fabricante','IP','Endereço físico (MAC)','Grupo','Confiável','Situação','Primeira vez','Última vez'];
const celula=x=>{x=String(x==null?'':x);if(/^[=+\-@\t\r]/.test(x))x="'"+x;return '"'+x.replace(/"/g,'""')+'"'};
function linhasInv(){return Object.entries(D.disp).sort((a,b)=>a[1].ip.localeCompare(b[1].ip,undefined,{numeric:true})).map(([m,v])=>[v.nome||v.nb||v.mdns||v.upnp_nome||v.host||'',v.meu?'Este computador':nomeTipo(v,D.info),v.fab||v.upnp_fab||'',v.ip,m==='este-pc'?'':m,v.grupo||'',v.meu?'':(v.conf?'Sim':'Não'),v.online?'Online':'Offline',v.primeira||'',v.ultima||''])}
$('#invCsv').onclick=()=>{const t=[CAB,...linhasInv()].map(l=>l.map(celula).join(';')).join('\r\n'),b=new Blob(['\ufeff'+t],{type:'text/csv;charset=utf-8'}),a=document.createElement('a');a.href=URL.createObjectURL(b);a.download='Inventario Sentinela '+new Date().toISOString().slice(0,10)+'.csv';document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000);aviso('Inventário exportado.')};
$('#invImp').onclick=()=>{let p=$('#invPrint');if(!p){p=el('div');p.id='invPrint';document.body.append(p)}p.textContent='';p.append(el('h2','','Inventário de aparelhos · Sentinela · '+new Date().toLocaleString('pt-BR')));
const tb=el('table'),th=el('tr');CAB.forEach(c=>th.append(el('th','',c)));tb.append(th);linhasInv().forEach(l=>{const r=el('tr');l.forEach(c=>r.append(el('td','',c)));tb.append(r)});p.append(tb);
document.body.classList.add('imprimindo');const fim=()=>document.body.classList.remove('imprimindo');window.addEventListener('afterprint',fim,{once:true});setTimeout(()=>{window.print();setTimeout(fim,1500)},50)};
$('#invModo').onclick=async()=>{const r=await post('/api/inv-modo',{on:!D.inv});if(r.ok){aviso(!D.inv?'Modo inventário ligado.':'Modo inventário desligado.');ciclo()}else aviso(r.erro||'Não consegui mudar.')};
$('#invTodos').onclick=async()=>{const n=Object.entries(D.disp).filter(([m,v])=>!v.conf&&!v.meu&&m!=='este-pc'&&!v.intruso).length;if(!n){aviso('Todos os aparelhos já são confiáveis.');return}if(!confirm('Marcar '+n+' aparelho(s) como confiáveis? Faça isso só se você reconhece todos eles.'))return;const r=await post('/api/conf-todos');aviso(r.ok?r.n+' aparelho(s) marcados como confiáveis.':(r.erro||'Não consegui.'));ciclo()};
$('#vmLista').onclick=()=>{modoAp='lista';try{localStorage.setItem('ap_modo','lista')}catch(e){}D&&aparelhos()};
$('#vmCards').onclick=()=>{modoAp='cartoes';try{localStorage.setItem('ap_modo','cartoes')}catch(e){}D&&aparelhos()};
$('#btnReid').onclick=()=>post('/api/reidentificar').then(()=>aviso('Identificando de novo… leva alguns segundos.'));
$('#btnRot').onclick=()=>post('/api/abrir-roteador').then(r=>aviso(r.ok?'Abrindo o painel do roteador no navegador.':(r.erro||'Não consegui abrir.')));
const ONDE={roteador:'Wi-Fi ou roteador',internet:'Internet (operadora)'};
function dur(a,b){const t=Math.max(0,Math.round(((b?new Date(b.replace(' ','T')):new Date())-new Date(a.replace(' ','T')))/1000));return t<60?t+' s':t<3600?Math.round(t/60)+' min':Math.floor(t/3600)+' h '+Math.round(t%3600/60)+' min'}
function linha(tb,cols){const tr=el('tr');cols.forEach(x=>tr.append(el('td','',String(x))));tb.append(tr)}
function historico(){const v=D.vel,u=v.lista[0],A=D.ajustes;$('#vPing').textContent=u&&u.ping!=null?u.ping+' ms':'-';$('#vPingR').textContent=u&&u.ping_rot!=null?u.ping_rot+' ms':'-';$('#vJit').textContent=u&&u.jitter!=null?u.jitter+' ms':'-';const lk=v.link||{};$('#vLink').textContent=u&&u.link_rx?u.link_rx+' Mbps':lk.rx?lk.rx+' Mbps':'-';$('#vLinkT').textContent=(u&&u.link_nome)||lk.nome?((u&&u.link_nome)||lk.nome)+' (negociado com o roteador)':'Aparece depois do primeiro teste';
const VA=$('#vAna');VA.textContent='';if(v.analise){v.analise.linhas.forEach(x=>VA.append(el('div','mut',x)))}else VA.append(el('div','mut','Faça um teste de velocidade para ver a análise.'));$('#vD').textContent=u&&u.down!=null?u.down+' Mbps':'-';$('#vU').textContent=u&&u.up!=null?u.up+' Mbps':'-';$('#vData').textContent=u?u.data.slice(5,16):'Nenhum teste ainda';
const bt=$('#vBtn');bt.disabled=v.rodando;bt.textContent=v.rodando?'Testando… (leva uns 20 s)':'Testar agora';const bt2=$('#vBtnTopo');bt2.disabled=v.rodando;bt2.textContent=bt.textContent;
$('#vNota').textContent=(A.vel_on?'Teste automático a cada '+A.vel_min+' min (mude em Configurações).':'Teste automático desligado (ligue em Configurações).')+' Cada teste usa de 30 a 210 MB, conforme a velocidade. Resultado em Mbps (megabits por segundo).';$('#vErro').textContent=v.erro?'Último teste: '+v.erro:'';
$('#velVazio').textContent=v.lista.length?'':'Quando houver testes, o gráfico aparece aqui.';grafVel($('#velGraf'),v.lista);const L2=v.lista.slice(0,24);$('#vAxL').textContent=L2.length>1?L2[L2.length-1].data.slice(5,16):'';$('#vAxR').textContent=L2.length?L2[0].data.slice(5,16):'';
const L=$('#vLista');L.textContent='';v.lista.slice(0,12).forEach(r=>linha(L,[r.data.slice(5,16),r.down??'-',r.up??'-',r.erro||'']));
const Q=$('#qLista');Q.textContent='';if(!D.quedas.length){const tr=el('tr'),td=el('td','vazio','Nenhuma queda registrada.');td.colSpan=4;tr.append(td);Q.append(tr)}
D.quedas.forEach(q=>linha(Q,[q.inicio.slice(5,16),q.fim?q.fim.slice(5,16):'em andamento',dur(q.inicio,q.fim),ONDE[q.tipo]||q.tipo]))}
const NIV={ruim:'--bad',aviso:'--warn',info:'--info',ok:'--ac'},ORD={ruim:0,aviso:1,info:2,ok:3};
const rodando=k=>D.otim.rodando.includes(k);
function botao(b,k,txt,run){const r=rodando(k);b.disabled=r;b.textContent=r?run:txt}
function cartao(it){const c=el('div','card sg n-'+String(it.nivel||'').replace(/[^a-z]/g,'')),t=el('div','top'),d=el('span','dot2');d.style.background=css(NIV[it.nivel]||'--mut');t.append(d,el('b','',it.titulo||''));c.append(t);
const tx=it.detalhe!==undefined?it.detalhe:it.texto;if(tx)c.append(el('div','mut',tx));if(it.dica)c.append(el('div','dica','O que fazer: '+it.dica));return c}
function persistUI(){const P=D.persist,R=$('#psRes');R.textContent='';botao($('#psBtn'),'persist','Verificar agora','Verificando…');
if(!P||!P.quando){R.append(el('div','mut',rodando('persist')?'Verificando…':'Ainda não verificado.'));return}
if(P.erro){R.append(el('div','mut',P.erro));return}
if(!P.mudancas.length)R.append(el('div','mut','Nenhuma mudança desde que o Sentinela guardou a foto ('+(P.base_em||'').slice(5,16)+'). Vigiando '+Object.values(P.contagem||{}).reduce((a,b)=>a+b,0)+' itens.'));
P.mudancas.forEach(m=>{const d=el('div','card sg n-'+m.nivel);d.append(el('div','n',(m.quando||'').slice(5,16)+' · '+({inicio:'Inicialização',servicos:'Serviço',tarefas:'Tarefa agendada',usuarios:'Usuário',admins:'Administrador',hosts:'Arquivo hosts',proxy:'Proxy',certs:'Certificado',portas:'Porta aberta'}[m.tipo]||m.tipo)),el('div','mut',m.texto));R.append(d)})}
function iscaUI(){const I=D.isca,R=$('#iscaRes'),S=$('#iscaSt');if(!I||!R)return;R.textContent='';$('#iscaOn').checked=!!I.on;
const nf=Object.keys(I.falhas||{}).length;
S.textContent=!I.on?'Desligada.':I.ativa?'Ligada em '+I.portas.length+' portas ('+I.portas.join(', ')+')'+(nf?'; '+nf+' em uso por outro programa e puladas.':'.')+' Toques até agora: '+I.total+'.':'Ligando… Se não ligar, outro programa pode estar usando todas as portas.';
if(I.on&&I.ativa&&!I.eventos.length)R.append(el('div','mut','Ninguém bateu nas portas falsas. É o que se espera.'));
(I.eventos||[]).forEach(e=>{const c=el('div','card sg n-'+e.nivel),b=el('button','btn sec','É meu, ignorar este aparelho');b.type='button';b.onclick=()=>post('/api/isca-ignorar',{ip:e.ip}).then(()=>{aviso('Aparelho ignorado.');ciclo()});
const bl=(I.bloqueados||[]).includes(e.ip),bb=el('button','btn sec',bl?'Já bloqueado':'Bloquear neste computador');bb.type='button';bb.disabled=bl||rodando('bloqueio');bb.onclick=()=>post('/api/bloquear',{ip:e.ip,bloquear:true}).then(r=>{if(r.erro)aviso(r.erro);[800,4000,12000].forEach(t=>setTimeout(ciclo,t))});
const ac=el('div','acts');ac.append(bb,b);c.append(el('div','n',(e.quando||'').slice(5,16)+' · '+e.ip+(e.nome?' ('+e.nome+')':'')+' · porta '+e.porta),el('div','mut',e.texto),ac);R.append(c)});
const BL=$('#iscaBloq');BL.textContent='';if(I.bloqueio&&I.bloqueio.msg)BL.append(el('div','mut',I.bloqueio.msg));
(I.bloqueados||[]).forEach(ip=>{const l=el('div','acts'),u=el('button','btn sec','Desbloquear');u.type='button';u.disabled=rodando('bloqueio');u.onclick=()=>post('/api/bloquear',{ip:ip,bloquear:false}).then(()=>[800,4000,12000].forEach(t=>setTimeout(ciclo,t)));l.append(el('span','n','Bloqueado: '+ip),u);BL.append(l)})}
function auditoriaUI(){const A=D.auditoria,R=$('#audRes');if(!R)return;R.textContent='';botao($('#audBtn'),'auditoria','Verificar agora','Verificando…');
const C=D.correcao||{};if(C.msg)R.append(el('div','mut',C.msg));
if(!A||!A.quando){R.append(el('div','mut',A&&A.erro?A.erro:rodando('auditoria')?'Verificando…':'Ainda não verificado.'));return}
(A.itens||[]).forEach(i=>{const c=el('div','card sg n-'+i.nivel);c.append(el('div','n',i.titulo));if(i.texto)c.append(el('div','mut',i.texto));if(i.aviso&&i.corrigivel)c.append(el('div','mut','Atenção: '+i.aviso));
const bt=(t,des)=>{const b=el('button','btn sec',t);b.type='button';b.disabled=rodando('correcao');b.onclick=()=>post('/api/corrigir',{chave:i.chave,desfazer:des}).then(r=>{if(r.erro)aviso(r.erro);[800,5000,15000,40000].forEach(t=>setTimeout(ciclo,t))});return b};
if(i.corrigivel){const a=el('div','acts');a.append(bt('Corrigir (pede administrador)',false));c.append(a)}else if(i.desfazivel){const a=el('div','acts');a.append(bt('Desfazer',true));c.append(a)}R.append(c)})}
function conexUI(){const X=D.conexoes,R=$('#cxRes');if(!R)return;R.textContent='';botao($('#cxBtn'),'conexoes','Verificar agora','Verificando…');
if(!X||!X.quando){R.append(el('div','mut',X&&X.erro?X.erro:rodando('conexoes')?'Verificando…':'Ainda não verificado.'));return}
if(!X.suspeitas.length){R.append(el('div','mut','Nada suspeito entre '+X.total+' conexões para a internet ('+(X.quando||'').slice(11,16)+').'));return}
X.suspeitas.forEach(a=>{const c=el('div','card sg n-'+a.nivel);c.append(el('div','n',a.n+' → '+a.i+':'+a.p),el('div','mut',a.motivo));if(a.c)c.append(el('div','mut',a.c));R.append(c)})}
function logonUI(){const L=D.logons,R=$('#lgRes');if(!R)return;R.textContent='';botao($('#lgBtn'),'logons','Ver tentativas','Lendo…');
if(L&&L.msg)R.append(el('div','mut',L.msg));
if(!L||!L.quando){if(!(L&&L.msg))R.append(el('div','mut',rodando('logons')?'Lendo…':'Ainda não verificado.'));return}
if(!L.total)R.append(el('div','mut','Nenhuma senha errada nas últimas 24 horas.'));
else R.append(el('div','mut',L.total+' senha(s) errada(s) nas últimas 24 horas'+(L.locais?' ('+L.locais+' digitadas neste próprio computador)':'')+'.'));
(L.itens||[]).forEach(i=>R.append(Object.assign(el('div','card sg n-'+i.nivel),{textContent:i.texto})))}
function defenderUI(){const F=D.defender,R=$('#dfRes');if(!R)return;R.textContent='';botao($('#dfBtn'),'defender','Verificar agora','Verificando…');
if(!F||!F.quando){R.append(el('div','mut',rodando('defender')?'Verificando…':'Ainda não verificado.'));return}
if(F.erro){R.append(el('div','mut',F.erro));return}
if(!F.ameacas.length){R.append(el('div','mut','Nenhuma ameaça registrada pelo Defender.'));return}
F.ameacas.slice(0,5).forEach(a=>{const c=el('div','card sg n-'+(a.resolvida?'info':'ruim'));c.append(el('div','n',(a.quando||'').slice(5,16)+' · '+a.nome),el('div','mut',(a.arquivo?a.arquivo+' · ':'')+(a.resolvida?'Tratada pelo Defender.':'Não resolvida: rode uma verificação completa.')));R.append(c)})}
function saudeUI(){const R=$('#saudeAlerta');if(!R)return;R.textContent='';((D.saude||{}).problemas||[]).forEach(t=>{const c=el('div','card sg n-ruim');c.append(el('div','n','Um vigia do Sentinela não está funcionando'),el('div','mut',t));R.append(c)})}
function seguranca(){saudeUI();persistUI();defenderUI();auditoriaUI();conexUI();logonUI();iscaUI();const s=D.seguranca,n=s.nota,run=rodando('seguranca');botao($('#sgBtn'),'seguranca','Verificar agora','Verificando…');
const cor=n==null?css('--mut'):n>=85?css('--ac'):n>=60?css('--warn'):css('--bad');$('#sgNota').textContent=n==null?'-':n;$('#sgNota').style.color=cor;
$('#sgTxt').textContent=n==null?(run?'Verificando…':'Ainda não verificado'):n>=85?'Rede bem protegida':n>=60?'Há pontos de atenção':'Precisa de atenção';
$('#sgBar').style.width=(n||0)+'%';$('#sgBar').style.background=cor;$('#sgQuando').textContent=s.quando?'Última verificação: '+s.quando.slice(5,16):'';
const L=$('#sgLista');L.textContent='';[...s.itens].sort((a,b)=>ORD[a.nivel]-ORD[b.nivel]).forEach(it=>L.append(cartao(it)));const PL=$('#prLista');PL.textContent='';(D.protecao||[]).forEach(it=>PL.append(cartao(it)))}
function otCanal(o){const b=$('#otCanal');b.textContent='';const c=o.canais;
if(!c){b.append(el('div','mut',rodando('canais')?'Analisando as redes vizinhas…':'Ainda não analisado (só funciona com Wi-Fi no Windows).'));return}
if(c.erro){b.append(el('div','mut',c.erro));return}
b.append(el('div','n','Você está no canal '+c.meu_canal+' ('+c.banda+')'),el('div','mut',c.vizinhas+' redes vizinhas visíveis'+(c.mesmo!=null?', '+c.mesmo+' no mesmo canal.':'.')));
if(c.pontos){const mx=Math.max(1,...Object.values(c.pontos));Object.entries(c.pontos).sort((a,b)=>a[0]-b[0]).forEach(([k,v])=>{const l=el('div','hb'),bar=el('div'),i=el('i');i.style.width=Math.max(3,100*v/mx)+'%';i.style.background=+k===c.melhor?css('--ac'):(+k===c.meu_canal?css('--warn'):css('--mut'));bar.append(i);
l.append(el('span','','Canal '+k+(+k===c.meu_canal?' (seu)':'')),bar,el('span','mut',String(v)));b.append(l)});b.append(el('div','mut','Quanto menor a barra, mais livre o canal.'))}
const d=el('div','dica',c.dica||'');d.style.marginTop='8px';b.append(d)}
function otDns(o){const d=o.dns,t=$('#otDnsT'),B=$('#otDns');B.textContent='';t.hidden=!d;$('#otDnsRec').textContent=d?d.rec:(rodando('dns')?'Testando…':'');
if(d)d.linhas.forEach(x=>linha(B,[x.nome+(x.atual?' (em uso)':''),x.servidor,x.ms==null?'sem resposta':x.ms+' ms',x.falhas||'-']))}
function dnsCtl(o){const c=o.dns_ctl||{},m=o.dns&&o.dns.melhor,u=$('#btnDnsUsar'),v=$('#btnDnsVoltar'),alvo=c.pendente||m;
u.hidden=!(alvo&&o.dns&&/Vale trocar/.test(o.dns.rec));if(!u.hidden){u.textContent='Trocar para '+alvo.nome+' ('+alvo.ms+' ms)';u.dataset.s=alvo.servidor}u.disabled=v.disabled=!!c.ocupado;v.hidden=!c.trocado;$('#dnsAuto').checked=!!c.auto;
$('#dnsCtl').textContent=(c.ocupado?'Trocando… confirme a janela do Windows, se aparecer. ':'')+(c.msg||'')+(c.dominio?' Este computador está em um domínio de empresa: troque o DNS só se souber o que faz.':'')+(c.auto&&c.admin===false?' Para trocar sem perguntar, abra a Sentinela como administrador; senão ela só avisa.':'')}
function otCarga(o){const b=$('#otCarga');b.textContent='';const c=o.carga;if(!c){b.append(el('div','mut',rodando('carga')?'Testando… (uns 10 segundos)':'Ainda não testado.'));return}
if(c.erro){b.append(el('div','mut',c.erro));return}
const cor=css({A:'--ac',B:'--ac',C:'--warn',D:'--bad'}[c.nota]);const v=el('div','v','Nota '+c.nota+' · '+c.texto);v.style.color=cor;b.append(v,
el('div','mut','Latência parada: '+c.parado+' ms · com a internet ocupada: '+c.carregado+' ms (+'+c.aumento+' ms). Testado em '+c.quando.slice(5,16)+'.'))}
function otimizacao(){const o=D.otim,R=$('#otRec');R.textContent='';
if(!o.recomendacoes.length)R.append(cartao({nivel:'ok',titulo:'Nenhum ajuste necessário agora',texto:'Rode os testes abaixo para uma análise mais completa.'}));
o.recomendacoes.forEach(r=>R.append(cartao(r)));
$('#otQ').textContent=o.qualidade?o.qualidade.texto:'-';$('#otQt').textContent=o.qualidade?'Nota '+o.qualidade.pontos+'/100 · oscilação '+(o.jitter??'-')+' ms':'Medindo…';
$('#otT').textContent=o.trafego?o.trafego.baixa+' / '+o.trafego.envia:'-';
$('#otPlano').textContent=o.plano?o.plano+' Mbps':'-';$('#otPlanoT').textContent=o.plano?(o.melhor_down?'Melhor teste recente: '+o.melhor_down+' Mbps ('+Math.round(100*o.melhor_down/o.plano)+'%)':'Faça um teste de velocidade em Histórico.'):'Informe o seu plano em Configurações para comparar.';
otCanal(o);otDns(o);dnsCtl(o);otCarga(o);botao($('#btnCanal'),'canais','Analisar agora','Analisando…');botao($('#btnDns'),'dns','Testar DNS','Testando…');botao($('#btnCarga'),'carga','Testar agora','Testando…')}
function calcSub(t){t=t.trim();let m=t.match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})\s*\/\s*(\d{1,2})$/),p;
if(m)p=+m[5];else{m=t.match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})\s+(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/);if(!m)return null;const mk=m.slice(5,9).map(Number);if(mk.some(x=>x>255))return null;const mv=((mk[0]<<24)|(mk[1]<<16)|(mk[2]<<8)|mk[3])>>>0,inv=(~mv)>>>0;if(((inv+1)&inv)!==0)return null;p=32-Math.round(Math.log2(inv+1))}
const o=m.slice(1,5).map(Number);if(o.some(x=>x>255)||p>32)return null;const ip=((o[0]<<24)|(o[1]<<16)|(o[2]<<8)|o[3])>>>0,mask=p===0?0:((0xFFFFFFFF<<(32-p))>>>0),rede=(ip&mask)>>>0,bc=(rede|((~mask)>>>0))>>>0,f=n=>[n>>>24,(n>>>16)&255,(n>>>8)&255,n&255].join('.');
const hosts=p===32?1:p===31?2:Math.pow(2,32-p)-2,ini=p>=31?rede:rede+1,fim=p>=31?bc:bc-1;const priv=o[0]===10||(o[0]===172&&o[1]>=16&&o[1]<=31)||(o[0]===192&&o[1]===168)||(o[0]===169&&o[1]===254)||(o[0]===100&&o[1]>=64&&o[1]<=127);
return[['Rede',f(rede)+'/'+p],['Máscara',f(mask)],['Endereço de broadcast',f(bc)],['Primeiro endereço utilizável',f(ini)],['Último endereço utilizável',f(fim)],['Quantidade de aparelhos',hosts.toLocaleString('pt-BR')],['Tipo',priv?'Endereço privado (rede local)':'Endereço público']]}
function ftTabela(cab,linhas){const w=el('div','tw');w.style.marginTop='0';const t=document.createElement('table'),h=document.createElement('thead'),r=document.createElement('tr');cab.forEach(c=>r.append(el('th','',c)));h.append(r);t.append(h);const b=document.createElement('tbody');linhas.forEach(l=>{const tr=document.createElement('tr');l.forEach(c=>{const td=document.createElement('td');if(c instanceof Node)td.append(c);else td.textContent=c;tr.append(td)});b.append(tr)});t.append(b);w.append(t);return w}
function ferramentas(){const F=D.ferr||{};const T=F.trace,R=$('#ftTraceRes');const rod=rodando('trace');$('#ftTrace').disabled=rod;$('#ftTraceSt').textContent=rod?'Traçando… leva até 1 minuto.':'';
if(!rod||T){R.textContent='';if(T){if(T.erro){R.append(el('div','mut',T.erro))}else{const v=el('div','n ft-'+T.nivel,T.texto);v.style.marginBottom='8px';R.append(v,ftTabela(['Salto','Onde','Endereço','Atraso',''],T.saltos.map(x=>{const b=el('div','ft-bar'),i=el('i');i.style.width=Math.min(100,(x.media||0)/2)+'%';b.append(i);return[String(x.n),x.tipo,x.ip||'-',x.media==null?'sem resposta':x.media+' ms',b]})),el('div','mut','Destino: '+T.destino+' · '+T.quando.slice(5,16)))}}}
const C=F.conex,CR=$('#ftConexRes');$('#ftConexBt').disabled=rodando('conex');CR.textContent='';
if(!C)CR.append(el('div','mut',rodando('conex')?'Lendo as conexões…':'Clique em Atualizar.'));else if(C.erro)CR.append(el('div','mut',C.erro));else{CR.append(el('div','mut',C.total+' conexões abertas, de '+C.programas.length+' programa(s) · '+C.quando.slice(11,16)));
CR.append(ftTabela(['Programa','Conexões','Destinos','Portas',''],C.programas.map(x=>{const f=el('span');if(x.risco)f.append(el('span','tag risco','porta de risco'));if(x.externo&&!x.risco)f.append(el('span','tag','internet'));return[x.programa,String(x.n),x.destinos.join(', ')+(x.n>x.destinos.length?'…':''),x.portas.join(', '),f]})))}
const WF=F.wifi,WFR=$('#ftWifiRes');$('#ftWifiBt').disabled=rodando('canais');WFR.textContent='';
if(!WF)WFR.append(el('div','mut',rodando('canais')?'Procurando…':'Clique em Procurar agora.'));else if(WF.erro)WFR.append(el('div','mut',WF.erro));else{
const resumo=WF.total+' rede(s) por perto'+(WF.abertas?' · '+WF.abertas+' sem senha':'')+(WF.fracas?' · '+WF.fracas+' com proteção antiga':'');
WFR.append(el('div','n ft-'+(WF.gemea?'ruim':WF.abertas||WF.fracas?'atencao':'ok'),WF.gemea?'Atenção: há uma rede falsa com o nome da sua. Não conecte nela.':resumo));if(WF.gemea)WFR.append(el('div','mut',resumo));
const SEGT={aberta:['risco','Sem senha'],fraca:['risco','Proteção antiga'],empresa:['','Empresarial'],ok:['','Protegida']};
WFR.append(ftTabela(['Rede','Sinal','Canal','Proteção',''],WF.lista.map(g=>{const b=el('div','ft-bar'),i=el('i');i.style.width=g.sinal+'%';b.append(i);const st=SEGT[g.seg]||['',''],f=el('span');f.append(el('span','tag '+st[0],st[1]));if(g.minha)f.append(el('span','tag','sua rede'));if(g.gemea)f.append(el('span','tag risco','nome igual ao seu'));return[g.nome,b,g.canais.join(', ')+' ('+g.banda+')',f,g.sinal+'%']})),el('div','mut','Atualizado às '+WF.quando.slice(11,16)))}
const DN=F.dns,DR=$('#ftDnRes');$('#ftDnBt').disabled=rodando('dnsq');DR.textContent='';if(DN){if(DN.erro)DR.append(el('div','mut',DN.erro));else{DR.append(el('div','n ft-'+(DN.ok?(DN.respostas.length?'ok':'atencao'):'ruim'),DN.rcode+(DN.ok&&!DN.respostas.length?' (sem registros desse tipo)':'')),el('div','mut',DN.tipo+' de '+DN.nome+' em '+DN.servidor+' · '+DN.ms+' ms'+(DN.truncada?' · resposta cortada (muito longa)':'')));if(DN.respostas.length)DR.append(ftTabela(['Tipo','Valor','Validade'],DN.respostas.map(x=>[x.tipo,x.texto,x.ttl+' s'])))}}
const MT=F.mtu,MR=$('#ftMtuRes');$('#ftMtuBt').disabled=rodando('mtu');MR.textContent='';if(!MT)MR.append(el('div','mut',rodando('mtu')?'Medindo…':'Clique em Medir.'));else if(MT.erro)MR.append(el('div','mut',MT.erro));else MR.append(el('div','n ft-'+MT.nivel,MT.mtu+' bytes'),el('div','mut',MT.texto+' ('+MT.quando.slice(5,16)+')'));
const NT=F.nat,NTR=$('#ftNatRes');$('#ftNatBt').disabled=rodando('nat');NTR.textContent='';if(!NT)NTR.append(el('div','mut',rodando('nat')?'Verificando…':'Clique em Verificar.'));else if(NT.erro)NTR.append(el('div','mut',NT.erro));else{NTR.append(el('div','n ft-'+NT.nivel,NT.texto),el('div','mut',(NT.ips&&NT.ips.length?'Endereços vistos: '+NT.ips.join(', ')+' · ':'')+NT.quando.slice(5,16)))}
const PT=F.porta,PR=$('#ftPtRes');$('#ftPtBt').disabled=rodando('porta');PR.textContent='';if(PT){if(PT.erro)PR.append(el('div','mut',PT.erro));else PR.append(el('div','n ft-'+(PT.estado==='aberta'?'ok':PT.estado==='fechada'?'atencao':'ruim'),PT.host+':'+PT.porta+' · '+PT.estado),el('div','mut',PT.texto+' ('+PT.ms+' ms)'))}
const CT=F.cert,CTR=$('#ftCtRes');$('#ftCtBt').disabled=rodando('cert');CTR.textContent='';if(CT){if(CT.erro)CTR.append(el('div','mut',CT.erro));else{CTR.append(el('div','n ft-'+(CT.valido?(CT.dias<=14?'atencao':'ok'):'ruim'),CT.texto));if(CT.emissor)CTR.append(el('div','mut','Emitido por: '+CT.emissor+' · para: '+CT.para+' · vence em '+CT.ate+' · '+CT.tls)) }}
const WS=$('#ftWolSel');if(WS.dataset.n!==String(Object.keys(D.disp).length)||!WS.options.length){WS.textContent='';Object.entries(D.disp).filter(([m])=>m!=='este-pc').sort((a,b)=>(a[1].nome||a[1].fab||a[0]).localeCompare(b[1].nome||b[1].fab||b[0])).forEach(([m,x])=>{const o=document.createElement('option');o.value=m;o.textContent=(x.nome||x.fab||'Aparelho')+' · '+(x.ip||m);WS.append(o)});WS.dataset.n=String(Object.keys(D.disp).length)}
const WL=F.wol,WR=$('#ftWolRes');$('#ftWolBt').disabled=rodando('wol');WR.textContent=WL?(WL.erro||('Sinal enviado para '+WL.nome+' às '+WL.quando.slice(11,16)+'. Se ele estiver configurado, liga em instantes.')):'';
const I=F.ippub||{};$('#ftIp').textContent=I.ip||'-';$('#ftIpBt').disabled=rodando('ippub');$('#ftIpT').textContent=I.ip?('País: '+(I.pais||'?')+(I.colo?' · servidor '+I.colo:'')+' · consultado às '+(I.quando||'').slice(11,16)):(I.erro||'Consultando…');
$('#ftIpH').textContent=I.hist&&I.hist.length?'Mudou '+I.hist.length+' vez(es). Última: '+I.hist[I.hist.length-1].quando.slice(5,16)+' ('+I.hist[I.hist.length-1].de+' → '+I.hist[I.hist.length-1].para+').':(I.ip?'Ainda não mudou desde que a Sentinela começou a anotar.':'');
const N=F.rede,NR=$('#ftRedeRes');$('#ftRedeBt').disabled=rodando('cfgrede');NR.textContent='';
if(!N)NR.append(el('div','mut',rodando('cfgrede')?'Lendo…':'Clique em Ler de novo.'));else if(N.erro)NR.append(el('div','mut',N.erro));else N.placas.forEach(p=>{const c=el('div','mut');c.style.cssText='padding:8px 0;border-bottom:1px solid var(--line)';const t=el('div','n',p.nome+(p.desc?' · '+p.desc:''));c.append(t,document.createTextNode('IP '+p.ip+'/'+p.prefixo+' · roteador '+(p.gw||'-')+' · DNS '+((p.dns||[]).join(', ')||'-')+' · MAC '+(p.mac||'-')+' · velocidade '+(p.vel||'-')+' · '+(p.estado||'')));NR.append(c)})}
const ftSubUI=()=>{const r=calcSub($('#ftSub').value),B=$('#ftSubRes');B.textContent='';if(!r){B.append(el('div','mut','Formato não reconhecido. Exemplo: 192.168.1.0/24'));return}r.forEach(([a,b])=>{const l=el('div','spread');l.append(el('span','mut',a),el('b','',b));B.append(l)})};
$('#ftSub').oninput=ftSubUI;ftSubUI();
$('#ftTrace').onclick=async()=>{const r=await post('/api/ferr-trace',{destino:$('#ftDest').value});if(r.erro)aviso(r.erro);else setTimeout(ciclo,300)};
$('#ftWifiBt').onclick=()=>post('/api/ferr-wifi').then(()=>setTimeout(ciclo,300));
$('#ftDnS').onchange=()=>{$('#ftDnO').hidden=$('#ftDnS').value!=='outro'};
$('#ftDnBt').onclick=async()=>{let sv=$('#ftDnS').value;if(sv==='roteador')sv=(D.info&&D.info.gateway)||'';if(sv==='outro')sv=$('#ftDnO').value.trim();const r=await post('/api/ferr-dns',{nome:$('#ftDnN').value,tipo:$('#ftDnT').value,servidor:sv});if(r.erro)aviso(r.erro);else setTimeout(ciclo,300)};
$('#ftMtuBt').onclick=()=>post('/api/ferr-mtu').then(()=>setTimeout(ciclo,300));
$('#ftNatBt').onclick=()=>post('/api/ferr-nat').then(()=>setTimeout(ciclo,300));
$('#ftPtBt').onclick=async()=>{const r=await post('/api/ferr-porta',{host:$('#ftPtHost').value,porta:$('#ftPtPorta').value});if(r.erro)aviso(r.erro);else setTimeout(ciclo,300)};
$('#ftCtBt').onclick=async()=>{const r=await post('/api/ferr-cert',{host:$('#ftCtHost').value});if(r.erro)aviso(r.erro);else setTimeout(ciclo,300)};
$('#ftWolBt').onclick=async()=>{if(!$('#ftWolSel').value)return;const r=await post('/api/ferr-wol',{mac:$('#ftWolSel').value});if(r.erro)aviso(r.erro);else setTimeout(ciclo,300)};
$('#ftConexBt').onclick=()=>post('/api/ferr-conex').then(()=>setTimeout(ciclo,300));$('#ftIpBt').onclick=()=>post('/api/ferr-ippub').then(()=>setTimeout(ciclo,300));$('#ftRedeBt').onclick=()=>post('/api/ferr-rede').then(()=>setTimeout(ciclo,300));
const IR=[['geral','Visão geral','velocidade latência ping estado'],['ocorr','O que aconteceu','queda operadora roteador culpa problema internet caiu'],['diag','Diagnóstico','problema travando lento'],['aparelhos','Aparelhos','dispositivos conferir checklist inventário grupos'],['roteador','Roteador','senha wifi trocar'],['historico','Velocidade','teste internet operadora relatório'],['seguranca','Segurança','proteção firewall defender portas'],['empresa','Empresa','serviços servidores'],['ferramentas','Ferramentas','traceroute rota ip público conexões sub-rede cgnat porta certificado wake on lan ligar'],['otimizacao','Otimização','dns canal wifi inicialização'],['limpeza','Limpeza','arquivos temporários lixo'],['registro','Registro','eventos histórico log'],['alertas','Alertas','telegram avisos'],['config','Configurações','resumo plano usuário dois passos']];
function abrirIr(){if($('#ir'))return;const o=el('div');o.id='ir';o.setAttribute('role','dialog');o.setAttribute('aria-modal','true');o.setAttribute('aria-label','Ir para uma função');const cx=el('div','cx'),i=document.createElement('input');i.type='search';i.placeholder='Ir para… (digite: velocidade, traceroute, senha wifi…)';i.autocomplete='off';i.setAttribute('aria-label','Buscar função');const ul=document.createElement('ul');ul.setAttribute('role','listbox');cx.append(i,ul);o.append(cx);document.body.append(o);let sel=0,lista=[];
const norm=t=>t.toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g,'');
const pintar=()=>{const q=norm(i.value.trim());lista=IR.filter(x=>(x[0]!=='ferramentas'||(D.eu&&D.eu.papel==='admin'))&&(!q||norm(x[1]+' '+x[2]).includes(q)));sel=Math.min(sel,Math.max(0,lista.length-1));ul.textContent='';lista.forEach((x,k)=>{const li=document.createElement('li');li.setAttribute('role','option');li.setAttribute('aria-selected',String(k===sel));li.append(el('span','',x[1]),el('small','',x[2].split(' ').slice(0,3).join(' · ')));li.onclick=()=>ir(x);ul.append(li)});if(!lista.length)ul.append(el('li','mut','Nada encontrado.'))};
const fechar=()=>{o.remove();document.removeEventListener('keydown',tec,true)};const ir=x=>{fechar();aba=x[0];mostrar()};
const tec=e=>{if(e.key==='Escape'){e.preventDefault();fechar()}else if(e.key==='ArrowDown'){e.preventDefault();sel=Math.min(lista.length-1,sel+1);pintar()}else if(e.key==='ArrowUp'){e.preventDefault();sel=Math.max(0,sel-1);pintar()}else if(e.key==='Enter'&&lista[sel]){e.preventDefault();ir(lista[sel])}};
document.addEventListener('keydown',tec,true);o.onclick=e=>{if(e.target===o)fechar()};i.oninput=()=>{sel=0;pintar()};pintar();i.focus()}
$('#btnIr').onclick=abrirIr;addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='k'&&!$('#troca')){e.preventDefault();abrirIr()}});
function limpeza(){const L=D.limpeza,G=$('#lpLista');G.textContent='';botao($('#lpTudo'),'limpeza','Limpar tudo','Limpando…');
Object.entries(L.descricoes).forEach(([k,[nome,desc]])=>{const c=el('div','card sg'),r=L.itens.find(x=>x.acao===k);c.append(el('div','n',nome),el('div','mut',desc));
if(r){const t=el('div','dica',(r.ok?'✓ ':'✗ ')+r.texto+' ('+r.quando.slice(11,16)+')');t.style.color=r.ok?css('--ac'):css('--bad');c.append(t)}
const ac=el('div','acts');ac.style.marginTop='8px';const b=el('button','btn sec',k==='ip'?'Renovar IP':'Limpar');b.disabled=L.rodando;
let conf_=0;b.onclick=()=>{if(k==='ip'&&!conf_){conf_=setTimeout(()=>{conf_=0;b.textContent='Renovar IP'},4000);b.textContent='Clique de novo: a conexão pode cair';return}clearTimeout(conf_);conf_=0;rodar_post('/api/limpeza',{acao:k},'Limpando…')};ac.append(b);
if(r&&r.admin){const a=el('button','btn','Tentar como administrador');a.onclick=()=>rodar_post('/api/limpeza',{acao:k,admin:true},'O Windows vai pedir sua confirmação.');ac.append(a)}c.append(ac);G.append(c)})}
const rodar_post=(rota,o,msg)=>post(rota,o).then(r=>{aviso(r.erro||(r.ok===false?'Já está em andamento.':msg));setTimeout(ciclo,400);setTimeout(ciclo,2500)});
$('#lpTudo').onclick=()=>rodar_post('/api/limpeza',{acao:'tudo'},'Limpando…');
$('#lpRot').onclick=()=>post('/api/abrir-roteador').then(r=>aviso(r.ok?'Abrindo o painel do roteador no navegador.':(r.erro||'Não consegui abrir.')));
function rotCarga(){const o=D.otim,b=$('#rcBox'),c=o.rot_carga,r=rodando('rotcarga');b.textContent='';botao($('#rcBtn'),'rotcarga','Testar o roteador agora','Testando… (uns 12 segundos)');
if(rcMsg)b.append(el('div','mut',rcMsg));if(!c){b.append(el('div','mut',r?'Testando… a internet vai ficar ocupada por alguns segundos.':'Ainda não testado.'));return}
if(c.erro){b.append(el('div','mut',c.erro));return}
const t=el('div','',c.titulo);t.style.cssText='font-weight:700;font-size:1.15em;color:'+css(NIV[c.nivel]||'--mut');b.append(t,el('div','mut',c.texto));
const f=ms=>ms==null?'sem resposta':ms+' ms';b.append(el('div','mut','Roteador ('+c.gw+'): '+f(c.parado)+' parado, '+f(c.carregado)+' ocupado (pior resposta '+f(c.pior)+'), perda de pacotes '+c.perda+'%. Internet: '+f(c.net_parado)+' parada, '+f(c.net_carregado)+' ocupada. Carga do teste: '+c.mbps+' Mbps. Teste de '+c.quando.slice(5,16)+'.'));
if(c.wifi)b.append(el('div','mut','Este computador está no Wi-Fi: parte da lentidão pode ser do sinal, e não do roteador. Para ter certeza, repita o teste com o computador ligado por cabo.'))}
function rtTiles(){const R=D.roteador,V=R.vigia||{},alt=V.alt||[],c=D.otim&&D.otim.rot_carga,T=$('#rtTiles');T.textContent='';
const mk=(nome,val,sub,nv,fn)=>{const b=el('button','tile '+nv);b.type='button';b.append(el('div','tn',nome),el('div','tv'+(String(val).length>6?' tvs':''),val),el('div','ts',sub));b.setAttribute('aria-label',nome+': '+val+'. '+sub);b.onclick=fn;return b};
const ir=id=>()=>{const e=document.getElementById(id);if(e)e.scrollIntoView({behavior:REDUZ?'auto':'smooth',block:'center'})};
T.append(mk('Endereço',R.ip||'-',R.fab?R.fab+(R.modelo?' '+R.modelo:''):'Roteador ainda não identificado',R.ip?'ok':'',ir('rtTitulo')));
T.append(mk('Vigia',!V.base?'Não gravado':alt.length?alt.length+' mudança(s)':'Normal',!V.base?'Clique para gravar o estado normal':alt.length?'Veja o que mudou':'Nada mudou no roteador',!V.base?'warn':alt.length?'bad':'ok',ir('rvTxt')));
T.append(mk('Aguenta carga',c&&!c.erro?c.titulo:'Não testado',c&&!c.erro?(c.parado==null?'':c.parado+' ms parado · '+(c.carregado==null?'sem resposta':c.carregado+' ms ocupado')):'Clique para testar',c&&!c.erro?(c.nivel==='ok'?'ok':c.nivel==='ruim'?'bad':'warn'):'',ir('rcBox')));
T.append(mk('Senha do Wi-Fi',R.senha_trocada?R.senha_trocada.split('-').reverse().join('/'):'Sem registro',R.senha_trocada?'Última troca registrada':'Troca não registrada',R.senha_trocada?'ok':'warn',ir('rtQuando')))}
function roteador(){rtTiles();rotCarga();const R=D.roteador,w=R.wifi||{};$('#rtTitulo').textContent='Seu roteador'+(R.fab?' ('+R.fab+')':'');
const ln=[];if(R.ip)ln.push('Endereço '+R.ip);if(R.modelo)ln.push('Modelo '+R.modelo);if(R.web)ln.push('Página: '+R.web);if(w.auth)ln.push('Segurança do Wi-Fi: '+w.auth);if(w.canal)ln.push('Canal '+w.canal);
$('#rtInfo').textContent=ln.join(' · ')||'Roteador ainda não identificado.';$('#rtMarca').textContent=R.dica||'O nome dos menus muda de marca para marca; procure por Wi-Fi ou Sem fio e por Administração ou Sistema.';
const m=R.marcados||[],L=$('#rtLista');L.textContent='';Object.entries(R.itens).forEach(([k,txt])=>{const d=el('label','ck'),c=document.createElement('input');c.type='checkbox';c.checked=m.includes(k);c.onchange=async()=>{await post('/api/rot-check',{item:k,marcado:c.checked});ciclo()};d.append(c,el('span','',txt));L.append(d)});
$('#rtProg').textContent=m.length+' de '+Object.keys(R.itens).length+' cuidados feitos';
$('#rtQuando').textContent=R.senha_trocada?'Última troca registrada em '+R.senha_trocada.split('-').reverse().join('/')+'.':'Nenhuma troca registrada ainda.'}
let senhaAtual='';
let wfSenha="",wfTempo=null;
function wfOcultar(){wfSenha="";clearTimeout(wfTempo);$('#wfSenha').textContent='Oculta'}
$('#wfMostrar').onclick=async()=>{const r=await post('/api/wifi-senha',{senha:$('#wfPw').value});$('#wfPw').value='';if(r.erro){wfOcultar();$('#wfInfo').textContent=r.erro+' Digite a senha do painel para ver a senha do Wi-Fi.';return}if(r.senha){wfSenha=r.senha;$('#wfSenha').textContent=r.senha;$('#wfInfo').textContent='Rede: '+r.ssid+'. Some sozinha em 30 segundos.';clearTimeout(wfTempo);wfTempo=setTimeout(wfOcultar,30000)}else{wfOcultar();$('#wfInfo').textContent=r.ssid?'O Windows não liberou a senha de "'+r.ssid+'". Feche o Sentinela, clique com o botão direito no atalho e escolha Executar como administrador, ou veja em Configurações do Windows > Rede > Wi-Fi > Propriedades.':'Você não está conectado a uma rede Wi-Fi (cabo não tem senha de Wi-Fi).'}};
$('#wfOcultar').onclick=()=>{wfOcultar();$('#wfInfo').textContent=''};
$('#wfCopiar').onclick=()=>{if(wfSenha)navigator.clipboard.writeText(wfSenha).then(()=>{$('#wfInfo').textContent='Copiada.'},()=>{})};
$('#pwGerar').onclick=async()=>{const r=await post('/api/senha-gerar',{tamanho:+$('#pwTam').value||16,tipo:$('#pwTipo').value});senhaAtual=r.senha;$('#pwSenha').textContent=r.senha;$('#pwForca').textContent='Força: '+r.forca+' (cerca de '+r.bits+' bits). Anote em lugar seguro antes de trocar no roteador.'};
$('#pwCopiar').onclick=()=>{if(!senhaAtual)return aviso('Gere uma senha primeiro.');navigator.clipboard.writeText(senhaAtual).then(()=>aviso('Senha copiada.'),()=>aviso('Não consegui copiar. Selecione o texto e copie.'))};
$('#pwTipo').onchange=()=>{$('#pwTam').max=$('#pwTipo').value==='max'?63:48};
$('#rtAbrir').onclick=()=>post('/api/abrir-roteador').then(r=>aviso(r.ok?'Abrindo o painel do roteador no navegador.':(r.erro||'Não consegui abrir.')));
$('#rtTrocou').onclick=()=>post('/api/senha-trocada').then(()=>{aviso('Troca registrada.');ciclo()});
$('#redeAutBtn').onclick=()=>post('/api/rede-varrer',{id:D.rede.id,varrer:true}).then(()=>{aviso('Busca de aparelhos autorizada nesta rede.');ciclo()});
let editRede=false;
function redesConfig(){if(editRede)return;const B=$('#redesLista');B.textContent='';D.redes.forEach(r=>{const l=el('div','rede'),n=el('input'),ck=el('label','chk'),c=document.createElement('input');n.type='text';n.value=r.nome;n.setAttribute('aria-label','Nome da rede');n.onfocus=()=>editRede=true;
n.onblur=async()=>{editRede=false;if(n.value.trim()&&n.value!==r.nome){await post('/api/rede-nome',{id:r.id,nome:n.value});aviso('Nome salvo.');ciclo()}};n.onkeydown=e=>{if(e.key==='Enter')n.blur()};
c.type='checkbox';c.checked=r.varrer;c.onchange=async()=>{await post('/api/rede-varrer',{id:r.id,varrer:c.checked});ciclo()};ck.append(c,'Procurar aparelhos');l.append(n);
if(r.atual)l.append(el('span','tag me','Rede atual'));l.append(ck);
if(!r.atual){const x=el('button','btn sec','Esquecer');let cf=0;x.onclick=async()=>{if(!cf){cf=setTimeout(()=>{cf=0;x.textContent='Esquecer'},4000);x.textContent='Clique de novo';return}await post('/api/rede-esquecer',{id:r.id});aviso('Rede esquecida.');ciclo()};l.append(x)}
l.append(el('span','mut',r.ultima?'visto '+r.ultima.slice(5,16):''));B.append(l)})}
const rodar_=(rota,msg)=>post(rota).then(r=>{aviso(r.erro||(r.ok===false?'Já está em andamento.':msg));setTimeout(ciclo,300)});
$('#sgBtn').onclick=()=>rodar_('/api/seguranca','Verificando a segurança…');
$('#sgRel').onclick=()=>post('/api/relatorio').then(r=>aviso(r.ok?'Relatório aberto no navegador.':(r.erro||'Não consegui criar.')));
$('#btnCanal').onclick=()=>rodar_('/api/canais','Analisando o Wi-Fi…');
$('#lxAnalisar').onclick=()=>post('/api/lixo-analisar').then(()=>setTimeout(ciclo,600));
$('#lxLimpar').onclick=()=>{const b=$('#lxLimpar');if(!lxConf){lxConf=setTimeout(()=>{lxConf=0;lixo()},5000);b.textContent='Clique de novo para apagar';return}clearTimeout(lxConf);lxConf=0;
post('/api/lixo-limpar',{ids:Object.keys(lxSel).filter(k=>lxSel[k])}).then(r=>{aviso(r.erro||(r.ok?'Limpando…':'Já está em andamento.'));setTimeout(ciclo,1000);setTimeout(ciclo,4000)})};
$('#iscaOn').onchange=e=>post('/api/isca-config',{ligada:e.target.checked}).then(()=>{aviso(e.target.checked?'Isca ligada.':'Isca desligada.');[500,2500].forEach(t=>setTimeout(ciclo,t))});
$('#dfBtn').onclick=()=>post('/api/defender-agora').then(()=>[400,3000,9000].forEach(t=>setTimeout(ciclo,t)));
$('#audBtn').onclick=()=>post('/api/auditoria-agora').then(()=>[400,3000,9000].forEach(t=>setTimeout(ciclo,t)));
$('#cxBtn').onclick=()=>post('/api/conexoes-agora').then(()=>[400,3000,9000].forEach(t=>setTimeout(ciclo,t)));
$('#lgBtn').onclick=()=>post('/api/logons-agora').then(()=>[1000,6000,20000,60000].forEach(t=>setTimeout(ciclo,t)));
$('#psBtn').onclick=()=>post('/api/persist-agora').then(()=>[400,3000,8000].forEach(t=>setTimeout(ciclo,t)));
$('#evBtn').onclick=()=>post('/api/eventos-win').then(()=>[400,3000,9000].forEach(t=>setTimeout(ciclo,t)));
$('#pcBtn').onclick=()=>post('/api/pc-saude').then(()=>setTimeout(ciclo,1500));
$('#inBtn').onclick=()=>post('/api/inicio-listar').then(()=>setTimeout(ciclo,1500));
$('#pgAlvo').onchange=()=>{$('#pgHost').hidden=$('#pgAlvo').value!=='outro'};
$('#pgBtn').onclick=()=>{const v=$('#pgAlvo').value==='outro'?$('#pgHost').value.trim():$('#pgAlvo').value;post('/api/ping',{host:v,n:20}).then(r=>{if(r.erro)aviso('Digite um destino válido, como google.com.');setTimeout(ciclo,500)})};
$('#auBtn').onclick=()=>post('/api/autoteste').then(()=>setTimeout(ciclo,800));
$('#opRel30').onclick=()=>post('/api/relatorio-operadora',{dias:30}).then(r=>aviso(r.ok?'Relatório aberto no navegador.':(r.erro||'Não consegui criar.')));
$('#opRel7').onclick=()=>post('/api/relatorio-operadora',{dias:7}).then(r=>aviso(r.ok?'Relatório aberto no navegador.':(r.erro||'Não consegui criar.')));
$('#dgRodar').onclick=()=>post('/api/diag-rodar').then(()=>{ciclo();aviso('Diagnóstico feito.')});
$('#dgHorasBtn').onclick=()=>post('/api/horas').then(ciclo);
$('#dgAppsBtn').onclick=()=>post('/api/apps').then(ciclo);
$('#dgRotaBtn').onclick=()=>post('/api/rota',{host:$('#dgHost').value.trim()}).then(r=>{if(r.erro)aviso('Digite um site válido, como google.com.');ciclo()});
$('#btnDnsUsar').onclick=()=>{post('/api/dns-aplicar',{servidor:$('#btnDnsUsar').dataset.s}).then(r=>aviso(r.ok?'Trocando o DNS… confirme a janela do Windows.':(r.erro||'Já tem uma troca em andamento.')))};
$('#btnDnsVoltar').onclick=()=>post('/api/dns-voltar').then(r=>aviso(r.ok?'Voltando o DNS… confirme a janela do Windows.':'Já tem uma troca em andamento.'));
$('#dnsAuto').onchange=e=>post('/api/dns-auto',{ligado:e.target.checked}).then(()=>aviso(e.target.checked?'Troca automática ligada.':'Troca automática desligada.'));
$('#btnDns').onclick=()=>rodar_('/api/dns-teste','Testando o DNS…');
$('#btnCarga').onclick=()=>rodar_('/api/carga-teste','Teste iniciado.');
$('#rcBtn').onclick=()=>post('/api/rot-carga-teste').then(r=>{rcMsg=r.erro||(r.ok===false?'Já está testando.':'');aviso(rcMsg||'Teste iniciado: a internet vai ficar ocupada por alguns segundos.');rotCarga();setTimeout(ciclo,300);setTimeout(ciclo,2500)});
$('#btnAtual').onclick=()=>{$('#atuTxt').textContent='Procurando…';aviso('Procurando atualização…');return post('/api/atualizacao').then(r=>{aviso(r.erro||(r.ok===false?'Já está procurando, aguarde um instante.':(r.resultado||'Verificado.')));[300,2500,6000].forEach(t=>setTimeout(ciclo,t))});};
$('#btnAtuAgora').onclick=()=>post('/api/atualizar-agora').then(r=>{aviso(r.ok?'Instalando… a Sentinela vai reiniciar sozinha.':(r.erro||'Não consegui.'));[300,2500].forEach(t=>setTimeout(ciclo,t))});
$('#updBtn').onclick=()=>post('/api/atualizar-agora').then(r=>aviso(r.ok?'Instalando… a Sentinela vai reiniciar sozinha.':(r.erro||'Não consegui.')));
let sair=0;$('#btnSair').onclick=async()=>{const b=$('#btnSair');if(!sair){sair=setTimeout(()=>{sair=0;b.textContent='Fechar o programa por completo'},4000);b.textContent='Clique de novo para confirmar';return}
await post('/api/encerrar');document.title='Sentinela encerrada';document.body.textContent='Sentinela encerrada. Pode fechar esta janela.'};
const TIPOS={sistema:'Sistema',aparelho:'Aparelhos',queda:'Quedas',velocidade:'Velocidade',alerta:'Alertas',seguranca:'Segurança',otimizacao:'Otimização'},COR={sistema:'--mut',aparelho:'--info',queda:'--bad',velocidade:'--ac',alerta:'--warn',seguranca:'--bad',otimizacao:'--info'};
function registro(){const f=$('#rFiltro').value,L=$('#rLista');L.textContent='';const ev=D.eventos.filter(e=>!f||e.tipo===f);
if(!ev.length){const tr=el('tr'),td=el('td','vazio','Nada registrado ainda.');td.colSpan=3;tr.append(td);L.append(tr)}
ev.forEach(e=>{const tr=el('tr'),t=el('td'),d=el('span','dot2');d.style.background=css(COR[e.tipo]||'--mut');t.append(d,TIPOS[e.tipo]||e.tipo);tr.append(el('td','',e.quando.slice(5,19)),t,el('td','',e.texto));L.append(tr)})}
$('#rFiltro').onchange=()=>D&&registro();
$('#btnDiagArq').onclick=()=>post('/api/diagnostico-arquivo').then(r=>aviso(r.ok?'Diagnóstico criado. Abrindo o arquivo…':(r.erro||'Não consegui criar.')));
$('#btnPasta').onclick=()=>post('/api/abrir-pasta').then(()=>aviso('Abrindo a pasta…'));
let ex=[];
function linhasEx(){const b=$('#extras');b.textContent='';ex.forEach((e,i)=>{const r=el('div','row'),n=el('input','g'),h=el('input','g'),x=el('button','btn sec','Remover');n.value=e.nome;h.value=e.host;n.placeholder='Nome (ex.: Servidor)';h.placeholder='Endereço (ex.: 192.168.0.10)';n.setAttribute('aria-label','Nome');h.setAttribute('aria-label','Endereço');n.oninput=()=>e.nome=n.value;h.oninput=()=>e.host=h.value;x.onclick=()=>{ex.splice(i,1);linhasEx()};r.append(n,h,x);b.append(r)})}
function carregarAjustes(){const a=D.ajustes;$('#aPing').value=a.int_ping;$('#aScan').value=a.int_scan;$('#aLat').value=a.lat_alta;$('#aVelOn').checked=a.vel_on;$('#aVelMin').value=a.vel_min;$('#aNovo').checked=a.alerta_novo;$('#aQueda').checked=a.alerta_queda;$('#aResumo').checked=a.resumo_on;$('#aLento').checked=a.lento_on;$('#aLentoN').value=a.lento_n;$('#aLentoP').value=a.lento_pct;if(document.activeElement!==$('#aResHora'))$('#aResHora').value=a.resumo_hora;$('#aBipe').checked=a.bipe;$('#aInicio').checked=a.inicio_win;$('#aNotif').checked=a.notif_win;$('#aSegundo').checked=a.segundo_plano;$('#aPlano').value=a.plano;$('#aOper').value=a.operadora||'';$('#aUrl').value=a.url_versao;$('#aAuto').checked=a.atualizar_auto;$('#verTxt').textContent=D.versao;$('#atuTxt').textContent=D.atualizacao.checado?'Última verificação: '+D.atualizacao.checado.slice(5,16)+(D.atualizacao.nova?' · versão '+D.atualizacao.nova+' disponível.':' · você está com a versão mais nova.'):'Nenhuma verificação ainda.';ex=a.extras.map(e=>({...e}));linhasEx()}
$('#addEx').onclick=()=>{if(ex.length<5){ex.push({nome:'',host:''});linhasEx()}};
$('#btnResumo').onclick=async()=>{const r=await post('/api/resumo-agora');aviso(r.ok?'Resumo enviado ao Telegram.':(r.erro||'Não consegui enviar.'))};
$('#btnAjustes').onclick=async()=>{const r=await post('/api/ajustes',{int_ping:+$('#aPing').value,int_scan:+$('#aScan').value,lat_alta:+$('#aLat').value,vel_on:$('#aVelOn').checked,vel_min:+$('#aVelMin').value,alerta_novo:$('#aNovo').checked,alerta_queda:$('#aQueda').checked,resumo_on:$('#aResumo').checked,lento_on:$('#aLento').checked,lento_n:+$('#aLentoN').value||3,lento_pct:+$('#aLentoP').value||70,resumo_hora:+$('#aResHora').value||0,bipe:$('#aBipe').checked,inicio_win:$('#aInicio').checked,notif_win:$('#aNotif').checked,segundo_plano:$('#aSegundo').checked,plano:+$('#aPlano').value||0,operadora:$('#aOper').value.trim(),url_versao:$('#aUrl').value.trim(),atualizar_auto:$('#aAuto').checked,extras:ex});
aviso(r.ok?'Configurações salvas.':(r.erro||'Confira os valores e tente de novo.'));if(r.ok){await ciclo();carregarAjustes()}};
$('#btnSalvar').onclick=async()=>{const r=await post('/api/config',{token:$('#tok').value,chat:$('#chat').value});aviso(r.ok?'Salvo. Clique em Enviar teste.':(r.erro||'Não foi possível salvar.'));if(r.ok){$('#tok').value='';ciclo()}};
$('#btnTeste').onclick=async()=>{aviso('Enviando…');const r=await post('/api/telegram-teste');aviso(r.ok?'Mensagem enviada. Confira o Telegram.':'Não consegui enviar. Confira o token e o chat id, e se você mandou uma mensagem para o seu bot.')};
$('#rvAgora').onclick=()=>post('/api/rot-verificar').then(()=>{aviso('Verificando o roteador…');setTimeout(ciclo,600);setTimeout(ciclo,4000)});$('#rvAceitar').onclick=()=>post('/api/rot-aceitar').then(r=>{aviso(r.erro||'Pronto: este estado agora é o normal.');ciclo()});
$('#rpBtn3').onclick=()=>{$('#rpConf').hidden=false};$('#rpNao').onclick=()=>{$('#rpConf').hidden=true};$('#rpSim').onclick=()=>{$('#rpConf').hidden=true;post('/api/reiniciar-rede').then(r=>{aviso(r.ok?'Reiniciando… o Windows vai pedir sua permissão.':(r.erro||'Já está em andamento.'));setTimeout(ciclo,600)})};
$('#rpBtn').onclick=()=>post('/api/reparo',{completo:false}).then(()=>{aviso('Reparando…');setTimeout(ciclo,600)});$('#rpBtn2').onclick=()=>post('/api/reparo',{completo:true}).then(()=>{aviso('O Windows vai pedir sua permissão.');setTimeout(ciclo,600)});
$('#emTipo').onchange=()=>{const v=$('#emTipo').value;if(v!=='')$('#emPorta').value=v==='0'?'':v};
$('#emAdd').onclick=()=>{const n=$('#emNome').value.trim(),h=$('#emHost').value.trim(),p=+$('#emPorta').value||0;if(!n||!h){emMsg('Preencha o nome e o endereço.');return}if(emEdit.length>=30){emMsg('Limite de 30 serviços.');return}
emEdit.push({nome:n,host:h,porta:p,grupo:$('#emGrupo').value.trim()});['#emNome','#emHost','#emPorta'].forEach(i=>$(i).value='');emMsg('Adicionado: clique em Salvar lista.');empresa()};
$('#emSalvar').onclick=async()=>{const r=await post('/api/servicos-salvar',{itens:emEdit});if(r.ok){emIni=false;emMsg('Salvo: '+r.n+' serviço(s). A primeira verificação leva até 15 segundos.');setTimeout(ciclo,800);setTimeout(ciclo,4000)}else emMsg(r.erro||'Não consegui salvar.')};
$('#emCopiar').onclick=()=>navigator.clipboard.writeText(emResumoTxt()).then(()=>aviso('Resumo copiado.'),()=>aviso('Não consegui copiar.'));
$('#hMais').onclick=()=>{hMax+=20;historiaUI()};$('#hFiltro').onchange=()=>{hMax=8;historiaUI()};$('#hReg').onclick=()=>$('nav button[data-a=registro]').click();
$('#btnRemover').onclick=async()=>{await post('/api/telegram-remover');aviso('Alertas desligados.');ciclo()};
function quem(){const e=D.eu;if(!e)return;$('#quem').textContent='Entrou como '+e.usuario+' · '+e.papel_nome;$('#lnkAdm').hidden=e.papel!=='admin';
document.body.classList.toggle('leitura',e.papel!=='admin');if(e.papel!=='admin'&&aba==='ferramentas'){aba='geral'}tfUI();if(e.trocar)mostrarTroca()}
function mostrarTroca(){if($('#troca'))return;const o=el('div');o.id='troca';o.setAttribute('role','dialog');o.setAttribute('aria-modal','true');o.style.cssText='position:fixed;inset:0;z-index:99;background:rgba(0,0,0,.6);display:grid;place-items:center;padding:16px';
const c=el('div','card');c.style.cssText='max-width:420px;width:100%;display:grid;gap:10px';c.append(el('h3','','Troque a sua senha'),el('div','mut','A senha que você recebeu é provisória. Escolha uma senha só sua (mínimo 8 caracteres).'));
const mk=(ph,ac)=>{const i=document.createElement('input');i.type='password';i.maxLength=128;i.placeholder=ph;i.autocomplete=ac;i.setAttribute('aria-label',ph);return i};
const a=mk('Senha provisória','current-password'),n=mk('Senha nova','new-password'),f=mk('Repita a senha nova','new-password'),m=el('div','mut');m.setAttribute('role','alert');
const b=el('button','btn','Trocar senha');b.type='button';b.onclick=async()=>{const r=await post('/api/painel-trocar',{atual:a.value,nova:n.value,confirma:f.value});if(r.ok){o.remove();location.reload()}else m.textContent=r.erro||'Não consegui trocar.'};
const s2=el('button','btn sec','Sair');s2.type='button';s2.onclick=()=>post('/api/sair').then(()=>location.reload(),()=>location.reload());
c.append(a,n,f,m,b,s2);o.append(c);document.body.append(o);a.focus()}
function tfUI(){const e=D.eu;if(!e)return;const aberto=!$('#tfBox').hidden;
$('#tfStatus').textContent=e.totp?'Ativada: ao entrar, além da senha, você digita um código do celular.':'Desativada. Ativar protege a sua conta mesmo que alguém descubra a sua senha.';
$('#tfIni').hidden=!!e.totp||aberto;$('#tfDes').hidden=!e.totp;$('#tfCod').hidden=!(e.totp||aberto);$('#tfAtiv').hidden=!aberto}
let atv=0,ultAtv=0;['mousemove','keydown','click','touchstart'].forEach(ev=>addEventListener(ev,()=>{atv=Date.now()},{passive:true}));
setInterval(()=>{if(atv>ultAtv&&D&&D.eu&&D.eu.ocioso){ultAtv=atv;post('/api/atividade')}},30000);
const bloquear=()=>post('/api/sair').then(()=>location.reload(),()=>location.reload());
$('#btnBloq').onclick=$('#spBloq').onclick=bloquear;
$('#tfIni').onclick=async()=>{const r=await post('/api/totp-iniciar',{senha:$('#tfSenha').value});if(r.ok){$('#tfSeg').textContent=r.segredo;$('#tfBox').hidden=false;$('#tfSenha').value='';tfUI();$('#tfCod').focus()}else aviso(r.erro||'Não consegui iniciar.')};
$('#tfAtiv').onclick=async()=>{const r=await post('/api/totp-ativar',{codigo:$('#tfCod').value});if(r.ok){aviso('Verificação em dois passos ativada.');$('#tfBox').hidden=true;$('#tfCod').value='';await ciclo();tfUI()}else aviso(r.erro||'Não consegui ativar.')};
$('#tfDes').onclick=async()=>{const r=await post('/api/totp-desativar',{senha:$('#tfSenha').value,codigo:$('#tfCod').value});if(r.ok){aviso('Verificação em dois passos desativada.');$('#tfSenha').value='';$('#tfCod').value='';await ciclo();tfUI()}else aviso(r.erro||'Não consegui desativar.')};
$('#spTrocar').onclick=async()=>{const r=await post('/api/painel-trocar',{atual:$('#spAtual').value,nova:$('#spNova').value,confirma:$('#spConf').value});
if(r.ok){['#spAtual','#spNova','#spConf'].forEach(i=>$(i).value='');aviso('Senha trocada. Suas outras sessões foram encerradas.');ciclo()}else aviso(r.erro||'Não consegui trocar a senha.')};

let limpar=0;$('#btnLimpar').onclick=async()=>{const b=$('#btnLimpar');if(!limpar){limpar=setTimeout(()=>{limpar=0;b.textContent='Apagar histórico e registro'},4000);b.textContent='Clique de novo para confirmar';return}
clearTimeout(limpar);limpar=0;b.textContent='Apagar histórico e registro';await post('/api/limpar');aviso('Histórico e registro apagados.');ciclo()};
$('#vBtnTopo').onclick=()=>$('#vBtn').click();$('#vAjusta').onclick=()=>$('nav button[data-a=config]').click();
$('#vBtn').onclick=()=>post('/api/velocidade').then(()=>{aviso('Teste de velocidade iniciado.');setTimeout(ciclo,300)});
let hMax=8,guiaMac=null,emEdit=null,emIni=false;
const emFora=s=>s.estado==='fora',emStatus=s=>emFora(s)?'Fora do ar'+(s.fora_desde?' há '+duracao(s.fora_desde):''):s.estado==='lento'?'Lento · '+s.ms+' ms':s.estado==='ok'?'No ar · '+s.ms+' ms':'Verificando…';
function duracao(q){const p=q.split(/[- :]/).map(Number),m=Math.max(0,Math.round((Date.now()-new Date(p[0],p[1]-1,p[2],p[3],p[4],p[5]))/60000));return m<1?'menos de 1 min':m<60?m+' min':Math.floor(m/60)+' h '+String(m%60).padStart(2,'0')+' min'}
const pct=v=>v==null?'-':String(v).replace('.',',')+'%';
function badgeEmp(){const n=(D.servicos||[]).filter(emFora).length,b=$('#nEmp');b.hidden=!n;b.textContent=n}
function cartaoEmpresa(){const S=D.servicos||[];if(!S.length)return;const ok=S.filter(s=>s.estado==='ok'||s.estado==='lento').length,fora=S.filter(emFora).length,c=el('div','card'),v=el('div','v',ok+' de '+S.length);v.style.color=css(fora?'--bad':'--ac');
c.append(el('span','n','Serviços da empresa'),v,el('div','mut',fora?fora+' fora do ar':'Tudo funcionando'));c.style.cursor='pointer';c.onclick=()=>{aba='empresa';mostrar()};$('#gResumo').append(c)}
function empresa(){const S=D.servicos||[];if(!emIni){emIni=true;emEdit=S.map(s=>({nome:s.nome,host:s.host,porta:s.porta,grupo:s.grupo}))}
const fora=S.filter(emFora).length,ok=S.filter(s=>s.estado==='ok'||s.estado==='lento').length,N=$('#emNum');N.textContent=S.length?ok+' de '+S.length:'-';N.style.color=css(!S.length?'--mut':fora?'--bad':'--ac');
$('#emTxt').textContent=!S.length?'Nenhum serviço cadastrado ainda. Adicione abaixo.':fora?fora+' serviço(s) fora do ar agora':S.some(s=>s.estado==='?')?'Verificando…':'Tudo funcionando';
const G=$('#emGrupos');G.textContent='';const grupos={};S.forEach(s=>(grupos[s.grupo||'Geral']=grupos[s.grupo||'Geral']||[]).push(s));
Object.keys(grupos).sort().forEach(g=>{G.append(el('h3','',g));const gr=el('div','emg');grupos[g].sort((a,b)=>emFora(b)-emFora(a)||a.nome.localeCompare(b.nome)).forEach(s=>{const c=el('div','card emc '+(emFora(s)?'fora':s.estado)),st=el('div','st');st.append(el('i'),el('span','',s.nome));c.append(st,el('div','mut',s.host+(s.porta?':'+s.porta:' (ping)')),el('div','',emStatus(s)));
if(s.txt)c.append(el('div','por','Por quê: '+s.txt));c.append(el('div','por',s.medido_min<30?'Disponibilidade: coletando dados (medindo há '+s.medido_min+' min)':'Disponível: 24 h '+pct(s.up24)+' · 7 dias '+pct(s.up7)));gr.append(c)});G.append(gr)});
$('#emGrupoLista').textContent='';[...new Set(S.map(s=>s.grupo).filter(Boolean))].forEach(g=>{const o=document.createElement('option');o.value=g;$('#emGrupoLista').append(o)});
const L=$('#emLista');L.textContent='';emEdit.forEach((s,i)=>{const r=el('div','row');r.style.marginBottom='6px';r.append(el('span','',s.nome+' · '+s.host+(s.porta?':'+s.porta:' (ping)')+(s.grupo?' · '+s.grupo:'')));const x=el('button','btn sec','Remover');x.onclick=()=>{emEdit.splice(i,1);emMsg('Lista alterada: clique em Salvar lista.');empresa()};r.append(x);L.append(r)});
if(!emEdit.length)L.append(el('div','mut','Nenhum serviço na lista.'))}
function emMsg(t){$('#emMsg').textContent=t}
function emResumoTxt(){const S=D.servicos||[],h=new Date(),z=x=>String(x).padStart(2,'0'),fora=S.filter(emFora),ok=S.length-fora.length;let t='Sentinela, Empresa ('+z(h.getDate())+'/'+z(h.getMonth()+1)+' '+z(h.getHours())+':'+z(h.getMinutes())+')\n';
if(!S.length)return t+'Nenhum serviço cadastrado.';t+='Serviços funcionando: '+ok+' de '+S.length+'\n';fora.forEach(s=>t+='FORA DO AR: '+s.nome+' ('+s.host+(s.porta?':'+s.porta:'')+')'+(s.fora_desde?' há '+duracao(s.fora_desde):'')+(s.txt?'. '+s.txt:'')+'\n');
S.filter(s=>s.estado==='lento').forEach(s=>t+='Lento: '+s.nome+' ('+s.ms+' ms)\n');return t.trim()}
function vigiaUI(){const V=D.roteador.vigia||{},L=$('#rvLista');L.textContent='';const alt=V.alt||[];botao($('#rvAgora'),'rotvig','Verificar agora','Verificando…');
$('#rvAceitar').hidden=!alt.length;
$('#rvTxt').textContent=!V.base?'Ainda não gravei o estado normal do roteador. Clique em Verificar agora (leva alguns segundos).':alt.length?('Atenção: '+alt.length+' mudança(s) no roteador desde o estado normal.'):'Nenhuma mudança: o roteador está como foi gravado.';
alt.forEach(a=>{const r=el('div','hi '+a.nivel);r.append(el('i'));r.append(el('div','t',a.titulo));r.append(el('div','w',a.detalhe));L.append(r)});
$('#rvQuando').textContent=V.quando?'Última verificação: '+V.quando.slice(5,16)+' (a Sentinela confere sozinha a cada 30 minutos).':'';}
function reparoUI(){const R=D.reparo||{},c=$('#rpRes');botao($('#rpBtn'),'reparo','Reparo rápido','Reparando…');$('#rpBtn2').disabled=$('#rpBtn3').disabled=rodando('reparo');c.textContent='';if(!R.quando)return;
c.append(el('div','mut','Último reparo: '+R.quando.slice(5,16)+(R.reinicio?' (reinício da conexão)':R.completo?' (completo)':' (rápido)')));
(R.passos||[]).forEach(p=>c.append(el('div','',(p.ok?'✔ ':p.ignorado?'– ':'✖ ')+p.nome+(p.obs?' ('+p.obs+')':''))));
if(R.antes&&R.depois){const t=e=>'roteador '+(e.roteador==null?'sem resposta':e.roteador+' ms')+' · internet '+(e.internet==null?'sem resposta':e.internet+' ms')+' · nomes '+(e.dns?'ok':'falhando');c.append(el('div','mut','Antes: '+t(R.antes)));c.append(el('div','mut','Depois: '+t(R.depois)))}
c.append(el('div','',R.texto||''))}
function guia(mac,v){const g=el('div','guia'),fab=v.fab||v.upnp_fab,ol=el('ol');g.append(el('div','n','Como bloquear este aparelho'));
['Abra o painel do roteador (botão abaixo) e entre com o usuário e a senha dele.',
'Procure por “Controle de acesso”, “Filtro de MAC”, “Dispositivos conectados” ou “Bloqueio de dispositivos”. O nome muda de marca para marca.'+(D.roteador.dica?' Dica para o seu roteador: '+D.roteador.dica:''),
'Bloqueie este endereço: '+mac+' (IP '+v.ip+(fab?', '+fab:'')+').',
'Troque a senha do Wi-Fi por uma forte (aba Roteador). Só bloquear não basta: quem sabe a senha pode mudar o endereço do aparelho e voltar.',
'Volte aqui e clique em “Já bloqueei”. A Sentinela passa a vigiar e avisa se ele voltar à rede.'].forEach(t=>ol.append(el('li','',t)));g.append(ol);
if(privado(mac))g.append(el('div','mut','Atenção: este aparelho usa endereço privado (muda de tempos em tempos), então bloquear só pelo endereço pode não segurar. Trocar a senha do Wi-Fi é o mais importante.'));
const b=el('div','acts');const a1=el('button','btn sec','Abrir painel do roteador');a1.onclick=()=>post('/api/abrir-roteador').then(r=>aviso(r.ok?'Abrindo o painel do roteador.':(r.erro||'Não consegui abrir.')));
const a2=el('button','btn sec','Copiar endereço');a2.onclick=()=>navigator.clipboard.writeText(mac).then(()=>aviso('Endereço copiado.'),()=>aviso('Não consegui copiar.'));
const a3=el('button','btn','Já bloqueei: vigiar');a3.onclick=async()=>{await post('/api/intruso',{mac,marcado:true});guiaMac=null;aviso('Certo. Vou avisar se ele voltar.');ciclo()};
const a4=el('button','btn sec','Fechar');a4.onclick=()=>{guiaMac=null;aparelhos()};b.append(a1,a2,a3,a4);g.append(b);return g}
function quandoTxt(q){const p=q.split(/[- :]/).map(Number),d=new Date(p[0],p[1]-1,p[2],p[3],p[4]),h=new Date(),z=x=>String(x).padStart(2,'0'),hh=z(p[3])+':'+z(p[4]),dia=Math.round((new Date(h.getFullYear(),h.getMonth(),h.getDate())-new Date(p[0],p[1]-1,p[2]))/864e5);return (dia===0?'hoje ':dia===1?'ontem ':z(p[2])+'/'+z(p[1])+' ')+hh}
function historiaUI(){const L=$('#hLista');let it=D.historia||[];if($('#hFiltro').value==='p')it=it.filter(i=>i.nivel==='ruim'||i.nivel==='aviso');L.textContent='';
it.slice(0,hMax).forEach(i=>{const r=el('div','hi '+i.nivel);r.append(el('i'));const t=el('div','t');t.append(el('span','q',quandoTxt(i.quando)));t.append(document.createTextNode(i.titulo));r.append(t);if(i.porque){const w=el('div','w','Por quê: '+i.porque);r.append(w)}L.append(r)});
if(!it.length)L.append(el('div','mut','Nada para mostrar ainda. Quedas, lentidão e outros fatos aparecem aqui, com a causa provável.'));
$('#hRes').textContent=it.length>hMax?'Mostrando '+hMax+' de '+it.length:'';$('#hMais').hidden=it.length<=hMax}
function render(){if(!D)return;cabecalho();badgeEmp();if(aba==='geral'){geral();historiaUI();cartaoEmpresa()}else if(aba==='empresa')empresa();else if(aba==='diag')diagnostico();else if(aba==='ocorr')ocorrUI();else if(aba==='aparelhos'){if(!editando)aparelhos()}else if(aba==='seguranca')seguranca();else if(aba==='otimizacao'){otimizacao();pcInicio();eventosUI();reparoUI()}else if(aba==='limpeza'){limpeza();lixo()}else if(aba==='roteador'){roteador();vigiaUI()}else if(aba==='historico'){historico();dadosUso()}else if(aba==='registro')registro();else if(aba==='ferramentas')ferramentas()}
let ultTxt='',ultRen=0,oc=0;async function ciclo(){try{const rs=await fetch('/api/estado');if(rs.status===401){location.reload();return}const tx=await rs.text();D=JSON.parse(tx);if(D.token)TK=D.token;quem();LAT=D.ajustes.lat_alta;if(!temaOk){temaOk=true;tema=D.ajustes.tema||'auto';aplicarTema();ultTxt=tx;ultRen=Date.now()}else if(tx!==ultTxt||Date.now()-ultRen>10000){ultTxt=tx;ultRen=Date.now();render()}}catch(e){ultTxt='';$('#ver').textContent='Painel parado ou atualizando';$('#sub').textContent='Se uma janela nova abriu, use ela e feche esta. Se não, abra a Sentinela de novo pelo atalho.'}}
ciclo();setInterval(()=>{if(!document.hidden||++oc%5===0)ciclo()},2000);document.addEventListener('visibilitychange',()=>{if(!document.hidden)ciclo()});addEventListener('resize',render);
</script></body></html>
"""


def ja_rodando():
    """Se o painel já está aberto, devolve (porta, chave) para abrir só mais uma janela."""
    sessao = ler_json(ARQ_S, {})
    try:
        porta, chave = int(sessao["porta"]), str(sessao["key"])
        with urllib.request.urlopen(f"http://127.0.0.1:{porta}/api/id", timeout=1) as r:
            if r.read() == b"painel-rede":
                return porta, chave
    except Exception:
        pass
    return None


def deve_substituir(rodando, minha):
    """A cópia aberta é mais antiga (ou não sabe dizer a versão) que esta? Só então a nova assume o lugar. Função pura."""
    return versao_tupla(rodando) < versao_tupla(minha)


def parse_pid_porta(net, porta):
    """PID de quem escuta em 127.0.0.1:porta, a partir do texto do netstat -ano. Não depende do idioma. Função pura."""
    alvo = f"127.0.0.1:{porta}"
    for ln in net.splitlines():
        p = ln.split()
        if len(p) >= 5 and p[0].upper().startswith("TCP") and p[1] == alvo and p[2] in ("0.0.0.0:0", "*:*") and p[-1].isdigit():
            return int(p[-1])
    return None


def versao_aberta(porta):
    """Versão da Sentinela aberta nessa porta; '0' se for uma versão antiga que não informa."""
    try:
        with urllib.request.urlopen(f"http://127.0.0.1:{porta}/api/versao", timeout=2) as r:
            return str(json.loads(r.read().decode("utf-8", "ignore")).get("versao", "0"))
    except Exception:
        return "0"


def fechar_janelas_antigas():
    """Fecha a janela do painel (Edge/Chrome com o perfil da Sentinela) que ficou aberta da cópia antiga."""
    perfil = os.path.join(BASE, "perfil").replace("'", "''")
    ps("Get-CimInstance Win32_Process | Where-Object { $_.Name -in 'msedge.exe','chrome.exe' -and $_.CommandLine -like '*--user-data-dir=" + perfil + "*' } | ForEach-Object { Stop-Process -Id $_.ProcessId -Force -ErrorAction SilentlyContinue }", 20)


def substituir_aberta(porta):
    """Encerra a cópia antiga que responde nessa porta e espera ela liberar. Devolve True se conseguiu."""
    if not WIN:
        return False
    pid = parse_pid_porta(rodar(["netstat", "-ano", "-p", "TCP"], 10), porta)
    if not pid or pid == os.getpid():
        return False
    rodar(["taskkill", "/PID", str(pid), "/F"], 10)
    for _ in range(20):
        if not ja_rodando():
            fechar_janelas_antigas()
            return True
        time.sleep(0.5)
    return False


def abrir(url):
    """Abre o painel numa janela própria (sem barra de endereço), com perfil isolado do navegador."""
    if WIN:
        for c in (r"%ProgramFiles(x86)%\Microsoft\Edge\Application\msedge.exe",
                  r"%ProgramFiles%\Microsoft\Edge\Application\msedge.exe",
                  r"%ProgramFiles%\Google\Chrome\Application\chrome.exe",
                  r"%ProgramFiles(x86)%\Google\Chrome\Application\chrome.exe"):
            exe = os.path.expandvars(c)
            if os.path.exists(exe):
                subprocess.Popen([exe, f"--app={url}", "--window-size=1180,820",
                                  f"--user-data-dir={os.path.join(BASE, 'perfil')}",
                                  "--no-first-run", "--no-default-browser-check", "--disable-extensions"])
                return
    webbrowser.open(url)


def vigia():
    """Fecha o programa quando a janela do painel é fechada (sem acessos por 3 min)."""
    while True:
        time.sleep(10)
        if conf("segundo_plano") or (OCULTO and not ultimo[1]):
            continue  # modo segundo plano: continua vigiando mesmo sem a janela aberta
        if time.time() - ultimo[0] > 180:
            os._exit(0)


# ---- saúde do próprio Sentinela: relatório automático + vigia dos vigias ----
ARQ_SAUDE = os.path.join(BASE, "saude.json")
T_INICIO = time.time()
# nome: (rótulo, segundos até a 1ª leitura, intervalo entre leituras)
MONITORES = {
    "persist": ("Vigia de mudanças do Windows", 150, 20 * 60),
    "audit": ("Auditoria de segurança", 100, 30 * 60),
    "conx": ("Conexões suspeitas", 130, 5 * 60),
    "defender": ("Ameaças do Defender", 200, 15 * 60),
}
saude = {"quando": None, "problemas": [], "avisados": [], "pausa": 0, "ult": 0}


def _ts(txt):
    try:
        return datetime.strptime(str(txt), "%Y-%m-%d %H:%M:%S").timestamp()
    except Exception:
        return None


def avaliar_saude(agora_ts, inicio_ts, estados, win=True, pausa_ts=0):
    """Pura. estados: {nome: {"quando": texto|None, "erro": texto}}. Devolve lista de problemas {chave, nome, texto}."""
    out = []
    if not win:
        return out
    # depois de o computador dormir, os vigias precisam de um tempo para voltar: conta como se tivessem sido lidos na volta
    ativo = agora_ts - max(inicio_ts, pausa_ts)
    for chave, (rot, atraso, inter) in MONITORES.items():
        e = estados.get(chave) if isinstance(estados.get(chave), dict) else {}
        t = _ts(e.get("quando"))
        erro = str(e.get("erro") or "")[:120]
        if erro:
            continue  # falha de leitura costuma ser do ambiente (outro antivírus, sem administrador); fica no relatório e no cartão do próprio vigia, sem alarme
        if t is None:
            if ativo > atraso + 1.5 * inter + 60:
                out.append({"chave": chave, "nome": rot, "texto": f"{rot}: ainda não fez nenhuma leitura."})
        elif agora_ts - max(t, pausa_ts) > 2.5 * inter + 120:
            out.append({"chave": chave, "nome": rot, "texto": f"{rot}: parou de atualizar há {int((agora_ts - t) // 60)} min."})
    return out


def estados_monitores():
    return {"persist": dict(persist), "audit": dict(audit), "conx": dict(conx), "defender": dict(defender)}


def montar_saude():
    """Relatório de saúde em JSON simples (sem nenhum dado sensível)."""
    ag = time.time()
    est = estados_monitores()
    probs = avaliar_saude(ag, T_INICIO, est, WIN, saude["pausa"])
    mon = {}
    for k, (rot, atraso, inter) in MONITORES.items():
        e = est.get(k) or {}
        mon[k] = {"nome": rot, "ultima_leitura": e.get("quando"), "erro": str(e.get("erro") or "")[:120], "intervalo_min": inter // 60}
    auto = manut.get("auto") if isinstance(manut.get("auto"), dict) else {}
    falhas = [str(i.get("nome"))[:60] for i in (auto.get("itens") or []) if isinstance(i, dict) and i.get("ok") is False][:20]
    erros = [e for e in eventos if isinstance(e, dict) and e.get("tipo") == "sistema"
             and re.search(r"falhou|Erro interno|não está funcionando", str(e.get("texto")))][-20:]
    return {"gerado_em": agora(), "versao": VERSAO, "windows": bool(WIN), "ligado_ha_min": int((ag - T_INICIO) // 60),
            "monitores": mon, "problemas": [p_["texto"] for p_ in probs],
            "autoteste": {"quando": auto.get("quando"), "resumo": auto.get("resumo"), "falhas": falhas},
            "erros_recentes": [{"quando": e.get("quando"), "texto": str(e.get("texto"))[:160]} for e in erros],
            "telegram_configurado": bool(cfg.get("tg_token") and cfg.get("tg_chat")),
            "isca_ligada": bool(conf("isca_on"))}


_trava_saude = threading.Lock()


def verificar_saude():
    """Grava o relatório e avisa (uma vez por episódio) se algum vigia parou. Devolve os problemas novos."""
    with _trava_saude:  # o ciclo automático e o botão podem chamar ao mesmo tempo
        return _verificar_saude()


def _verificar_saude():
    ag = time.time()
    if saude["ult"] and ag - saude["ult"] > 6 * 60:  # ficou muito tempo sem rodar: o computador dormiu ou travou
        saude["pausa"] = ag
    saude["ult"] = ag
    salvar_json(ARQ_SAUDE, montar_saude())
    atuais = avaliar_saude(ag, T_INICIO, estados_monitores(), WIN, saude["pausa"])
    chaves = [p_["chave"] for p_ in atuais]
    novos = [p_ for p_ in atuais if p_["chave"] not in saude["avisados"]]
    saude["avisados"] = chaves  # quando volta ao normal, sai da lista e pode avisar de novo
    saude.update(quando=agora(), problemas=[p_["texto"] for p_ in atuais])
    for p_ in novos:
        txt = "Atenção: um vigia do Sentinela não está funcionando. " + p_["texto"]
        log("sistema", txt)
        avisar(txt, "seguranca")
    return novos


@resiliente
def loop_saude():
    time.sleep(30)
    n = 0
    while True:
        try:
            verificar_saude()
        except Exception as e:
            log("sistema", f"O relatório de saúde falhou: {str(e)[:80]}")
        n += 1
        time.sleep(5 * 60)


def main():
    if conferir_atualizacao_recente():
        reiniciar()
        return
    if "--reiniciar" in sys.argv:  # depois de atualizar: espera a versão antiga fechar
        for _ in range(40):
            if not ja_rodando():
                break
            time.sleep(0.5)
        if not OCULTO:
            fechar_janelas_antigas()
    ja = ja_rodando()
    trocou = False
    if ja and deve_substituir(versao_aberta(ja[0]), VERSAO) and substituir_aberta(ja[0]):
        trocou, ja = True, None
    if ja and OCULTO:
        return
    if ja:  # já está aberto: só traz uma janela
        abrir(f"http://127.0.0.1:{ja[0]}/?k={ja[1]}")
        return
    cfg.update(ler_json(ARQ_CFG, {}))
    if cfg.get("tema") == "auto" and not cfg.get("tema91"):  # 9.1: o escuro passa a ser o padrão, uma única vez
        cfg["tema"] = "escuro"
    cfg["tema91"] = True
    if not isinstance(cfg, dict) or sanear_cfg(cfg):
        log("sistema", "Alguns valores do arquivo de configuração estavam inválidos e voltaram ao padrão.")
    if proteger_pasta_dados():
        log("seguranca", "Pasta da Sentinela protegida: só o dono da conta, administradores do Windows e o Sistema têm acesso.")
    migrar_senha_antiga()
    carregar_bloqueio()
    if cfg.get("usuarios_ok") and not tem_usuarios():
        log("seguranca", "O arquivo de usuários não foi encontrado: o acesso ao painel ficou bloqueado até usar a chave de recuperação.")
        avisar("O arquivo de usuários da Sentinela sumiu. O painel só abre com a chave de recuperação do administrador.", "seguranca")
    redes_conh.update(limpar_redes(ler_json(ARQ_REDES, {})))
    eventos.extend(limpar_lista(ler_json(ARQ_E, []), limpar_evento, 500))
    try:
        _ip = ler_json(ARQ_IPPUB, {})
        if isinstance(_ip, dict):
            ippub.update({k: _ip[k] for k in ("ip", "pais", "colo", "quando") if isinstance(_ip.get(k), str)})
            ippub["hist"] = [h for h in _ip.get("hist", []) if isinstance(h, dict)][-30:]
    except Exception:
        pass
    acessos.extend(limpar_lista(ler_json(ARQ_ACESSO, []), limpar_acesso, 300))
    quedas.extend(limpar_lista(ler_json(ARQ_Q, []), limpar_queda, 200))
    lentidoes.extend(limpar_lista(ler_json(ARQ_LENT, []), limpar_lent, 100))
    fechar_quedas_orfas()
    serv_hist.update(limpar_serv_hist(ler_json(ARQ_SERV, {})))
    fechar_orfas_serv()
    vel.extend(limpar_lista(ler_json(ARQ_V, []), limpar_teste_vel, 300))
    trocar_rede(descobrir_perfil())
    log("sistema", f"Sentinela {VERSAO} iniciada.")
    if trocou:
        log("sistema", f"A cópia antiga da Sentinela foi fechada para abrir a {VERSAO}.")
    if not info["rede"]:
        log("sistema", "A busca de aparelhos está desativada: a rede não foi identificada ou não é uma rede privada.")
    threading.Thread(target=loop_ping, daemon=True).start()
    threading.Thread(target=loop_vel, daemon=True).start()
    threading.Thread(target=loop_pc, daemon=True).start()
    threading.Thread(target=loop_uso, daemon=True).start()
    _oui.update(carregar_oui())
    info["integridade"] = checar_integridade()
    if info["integridade"] == "alterado":
        log("seguranca", "ATENÇÃO: os arquivos do programa não conferem com os do instalador.")
    if conf("inicio_win"):
        threading.Thread(target=aplicar_inicio, args=(True,), daemon=True).start()
    for f in (loop_trafego, loop_seg, loop_canais, loop_atualizacao, loop_dns_auto, loop_rot_vigia, loop_servicos, loop_resumo, loop_ippub, loop_autoteste, loop_certificados, loop_eventos, loop_persistencia, loop_isca, loop_auditoria, loop_conexoes, loop_defender, loop_saude):
        threading.Thread(target=f, daemon=True).start()
    for f in (loop_ident, loop_scan, loop_rede):
        threading.Thread(target=f, daemon=True).start()
    SERVIDOR_ATIVO[0] = True
    srv = None
    for porta in range(8080, 8095):
        try:
            srv = Servidor(("127.0.0.1", porta), H)
            break
        except OSError:
            continue
    if not srv:
        print("Nenhuma porta livre entre 8080 e 8094. Feche outros programas e tente de novo.")
        return
    PORTA[0] = srv.server_port
    salvar_json(ARQ_S, {"porta": PORTA[0], "key": KEY})
    threading.Thread(target=vigia, daemon=True).start()
    threading.Thread(target=confirmar_atualizacao, daemon=True).start()
    url = f"http://127.0.0.1:{PORTA[0]}/?k={KEY}"
    print(f"Painel rodando em http://127.0.0.1:{PORTA[0]}\nDeixe esta janela aberta. Feche-a (ou Ctrl+C) para parar.")
    if not os.environ.get("SEM_NAVEGADOR") and not OCULTO:
        threading.Timer(1.0, lambda: abrir(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nEncerrado.")


if __name__ == "__main__":
    main()
