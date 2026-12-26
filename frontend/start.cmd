@echo off
chcp 65001 >nul
wsl.exe -d Ubuntu --cd "%~dp0" python3 run.py
pause
