@echo off
setlocal
title Instalar Python e Sentinela
cd /d "%~dp0"
if not exist "Instalar Sentinela.pyw" goto semarquivo
set "PYW="
where pyw >nul 2>nul
if not errorlevel 1 set "PYW=pyw"
if not defined PYW (
  where pythonw >nul 2>nul
  if not errorlevel 1 set "PYW=pythonw"
)
if defined PYW goto abrir

echo.
echo  Este computador ainda nao tem o Python, que a Sentinela usa.
echo  Posso instalar agora o Python oficial (gratuito, da Python Software Foundation).
echo  Nao precisa de administrador.
echo.
choice /c SN /m "Instalar o Python agora"
if errorlevel 2 goto fim
where winget >nul 2>nul
if errorlevel 1 goto manual
echo.
echo  Instalando o Python... aguarde, pode levar alguns minutos.
winget install -e --id Python.Python.3.12 --scope user --accept-package-agreements --accept-source-agreements
if errorlevel 1 winget install -e --id Python.Python.3.12 --accept-package-agreements --accept-source-agreements
if errorlevel 1 goto manual
echo.
echo  Python instalado. Abrindo o instalador da Sentinela...
start "" "%~dp0Instalar Sentinela.pyw"
goto fim

:abrir
start "" %PYW% "%~dp0Instalar Sentinela.pyw"
goto fim

:manual
echo.
echo  Nao consegui instalar o Python sozinho. Vou abrir a pagina oficial.
echo  Baixe o instalador, abra e clique em "Install Now".
echo  Depois, de dois cliques em "Instalar Sentinela.pyw".
start "" "https://www.python.org/downloads/windows/"
pause
goto fim

:semarquivo
echo.
echo  Nao achei o arquivo "Instalar Sentinela.pyw" nesta pasta.
echo  Deixe os dois arquivos juntos na mesma pasta e tente de novo.
pause

:fim
endlocal
