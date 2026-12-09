import sys,importlib.util,json,time as T,socket,random
R=sys.argv[1]; sp=importlib.util.spec_from_file_location("p",R+"/painel_rede.py"); P=importlib.util.module_from_spec(sp); sp.loader.exec_module(P)
ok=tot=0
def t(n,c,x=""):
    global ok,tot; tot+=1; ok+=bool(c); print(("  ok   " if c else "  FALHA ")+n, "" if c else x)
_real=T.sleep; P.time.sleep=lambda x:_real(0)
P.info["gateway"]="192.168.0.1"; P.info["ip"]="192.168.0.20"; P.info["rede"]="192.168.0.0/24"
orig=dict(rodar=P.rodar,ps=P.ps,cc=socket.create_connection,gai=socket.getaddrinfo)
def boom(*a,**k): raise OSError("sem rede")
def rnd(n=400): random.seed(n); return "".join(random.choice("abc 123\n\t:.-ÿ�%{}[]") for _ in range(n))
modos={"vazio":(lambda c,t=10:"",lambda c,t=25:""),"lixo":(lambda c,t=10:rnd(),lambda c,t=25:rnd(700)),
       "explode":(lambda c,t=10:(_ for _ in ()).throw(RuntimeError("x")),lambda c,t=25:(_ for _ in ()).throw(RuntimeError("x")))}
tarefas=[("seguranca",P.coletar_seguranca,()),("dns",P.testar_dns,()),("pcsaude",P.ler_saude_pc,()),("inicio",P.listar_inicio,()),
 ("apps",P.apps_internet,()),("horas",P.calc_horarios,()),("ping",P.fazer_ping,("1.1.1.1",5)),("rotvig",P.verificar_roteador,()),
 ("autoteste",P.autoteste,()),("lixo",P.analisar_lixo,()),("ippub",P.atualizar_ippub,()),("vel",P.teste_velocidade,())]
sess={"papel":"admin","usuario":"admin","nome":"Administrador"}
for modo,(r_,p_) in modos.items():
    P.rodar=r_; P.ps=p_; socket.create_connection=boom; socket.getaddrinfo=boom
    for k,f,a in tarefas:
        try:
            res=f(*a); exc=None
        except Exception as e:
            exc=e
        # exceção direta é aceita (em_fundo captura); o que importa é o estado final servir
        try:
            e=P.estado(sess); json.dumps(e); s_ok=True
        except Exception as ex:
            s_ok=False; exc=ex
        t(f"[{modo}] {k}: estado() continua funcionando",s_ok,exc)
    t(f"[{modo}] nada preso em 'rodando'", not P.vel_estado.get("rodando") and not P.ocupado, (P.vel_estado,P.ocupado))
P.rodar=orig["rodar"]; P.ps=orig["ps"]; socket.create_connection=orig["cc"]; socket.getaddrinfo=orig["gai"]
print(f"RESULTADO 131: {ok}/{tot}"); sys.exit(0 if ok==tot else 1)
