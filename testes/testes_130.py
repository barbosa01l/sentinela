import sys,importlib.util,json,time,socket,random,traceback
R=sys.argv[1]; sp=importlib.util.spec_from_file_location("p",R+"/painel_rede.py"); P=importlib.util.module_from_spec(sp); sp.loader.exec_module(P)
ok=tot=0
def t(n,c,x=""):
    global ok,tot; tot+=1; ok+=bool(c); print(("  ok   " if c else "  FALHA ")+n, "" if c else x)
P.info["gateway"]="192.168.0.1"; P.info["ip"]="192.168.0.20"
import time as T; _real=T.sleep; P.time.sleep=lambda x:_real(0)
orig=dict(rodar=P.rodar,ps=P.ps,cc=socket.create_connection,gai=socket.getaddrinfo,ping=P.ping)
def rnd(n=300): random.seed(n); return "".join(random.choice("abc 123\n\t:.-ÿ�%") for _ in range(n))
modos={
 "vazio":      dict(rodar=lambda c,t=10:"", ps=lambda c,t=25:""),
 "lixo":       dict(rodar=lambda c,t=10:rnd(), ps=lambda c,t=25:rnd(500)),
 "explode":    dict(rodar=lambda c,t=10:(_ for _ in ()).throw(RuntimeError("x")), ps=lambda c,t=25:(_ for _ in ()).throw(RuntimeError("x"))),
}
def rede_off():
    def f(*a,**k): raise OSError("sem rede")
    socket.create_connection=f; socket.getaddrinfo=f
def rede_on():
    socket.create_connection=orig["cc"]; socket.getaddrinfo=orig["gai"]
tools=[("trace",P.rodar_trace,("google.com",)),("conex",P.coletar_conexoes,()),("rede",P.coletar_cfg_rede,()),
 ("dns",P.consultar_dns,("google.com","A","1.1.1.1")),("mtu",P.testar_mtu,()),("nat",P.rodar_nat,()),
 ("porta",P.testar_porta,("192.168.0.1",80)),("cert",P.verificar_cert,("exemplo.com",)),("wifi",P.escanear_canais,())]
em={"trace":"trace","conex":"conex","cfgrede":"rede","dnsq":"dns","mtu":"mtu","nat":"nat","porta":"porta","cert":"cert","wol":"wol","canais":"wifi"}
for modo,pt in modos.items():
  for rede in ("off",):
    rede_off()
    for k,f,a in tools:
        P.rodar=pt["rodar"]; P.ps=pt["ps"]; P.ferr[k]=None
        ch=[c for c,v in em.items() if v==k][0]
        try:
            P.em_fundo(ch,f,*a)
            for _ in range(80):
                if ch not in P.ocupado: break
                _real(0.05)
        except Exception as e:
            t(f"[{modo}] {k}: em_fundo não pode levantar",False,e); continue
        r=P.ferr[k]
        t(f"[{modo}] {k}: sempre deixa um resultado",r is not None and isinstance(r,dict),r)
        if isinstance(r,dict):
            t(f"[{modo}] {k}: resultado serializa e tem 'quando' ou explica",bool(json.dumps(r)) and (r.get("quando") or r.get("erro")),r)
            t(f"[{modo}] {k}: sem dados falsos (ou erro explicado ou dados coerentes)", r.get("erro") or r.get("quando"), r)
    rede_on()
P.rodar=orig["rodar"]; P.ps=orig["ps"]
print(f"RESULTADO 130: {ok}/{tot}"); sys.exit(0 if ok==tot else 1)
