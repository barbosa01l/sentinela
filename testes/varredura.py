"""Varredura automática do Sentinela: roda as simulações de falha contra o painel_rede.py publicado.
Uso: python3 testes/varredura.py   (na pasta do projeto). Sai com código 0 se tudo passou."""
import subprocess, sys, os, py_compile
aqui = os.path.dirname(os.path.abspath(__file__)); raiz = os.path.dirname(aqui)
py_compile.compile(os.path.join(raiz, "painel_rede.py"), doraise=True)
falhou = 0
for t in ("testes_130.py", "testes_131.py"):
    r = subprocess.run([sys.executable, os.path.join(aqui, t), raiz], capture_output=True, text=True, timeout=600)
    ult = (r.stdout.strip().splitlines() or ["(sem saída)"])[-1]
    print(t, "->", ult)
    if r.returncode != 0:
        falhou += 1
        print("\n".join(l for l in r.stdout.splitlines() if "FALHA" in l)[:2000], r.stderr[-1500:])
sys.exit(1 if falhou else 0)
