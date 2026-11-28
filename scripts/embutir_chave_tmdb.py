"""Gera _chave_tmdb_embutida.py a partir da variável TMDB_API_KEY.

Roda só no build do .exe (GitHub Actions). A chave vem do secret do
repositório e nunca é commitada; o arquivo gerado está no .gitignore.
Ela vai mascarada (XOR + base64) para não aparecer como texto puro no
.exe; isso evita leitura casual, não é criptografia.
"""
import base64
import os
import secrets

chave = os.environ.get("TMDB_API_KEY", "").strip()

if not chave:
    print("Secret TMDB_API_KEY vazio: o .exe sai sem chave embutida.")
    raise SystemExit(0)

mascara = secrets.token_hex(16)
m = mascara.encode("ascii")
dados = bytes(b ^ m[i % len(m)] for i, b in enumerate(chave.encode("utf-8")))

with open("_chave_tmdb_embutida.py", "w", encoding="utf-8") as f:
    f.write(f'MASCARA = "{mascara}"\n')
    f.write(f'DADOS = "{base64.b64encode(dados).decode("ascii")}"\n')

print(f"Chave do TMDB embutida ({len(chave)} caracteres).")
