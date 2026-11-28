"""
Teste ao vivo da busca de metadados (precisa de internet).
Mostra o que cada fonte devolve para alguns títulos conhecidos e falha
se nenhuma palavra-chave vier de lugar nenhum.

    python testes/testar_metadados.py
"""
import importlib.util
import os
import sys
import time

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location(
    "na", os.path.join(RAIZ, "netflix_arquivos.py"))
na = importlib.util.module_from_spec(spec)
spec.loader.exec_module(na)

CASOS = [
    ("A Origem (2010)", "Filme"),
    ("Breaking Bad", "Série"),
    ("Dom Casmurro", "Livro"),
    ("O Senhor dos Anéis", "Livro"),
    ("Abbey Road", "Álbum"),
]

total = 0

print("== Preencher tudo (Wikipédia/Wikidata) ==")
for nome, tipo in CASOS:
    time.sleep(2)  # servidores do GitHub dividem IP: evita o limite da Wikipédia
    try:
        cands = na.buscar_candidatos(nome, tipo)
        escolhido = na.escolher_automatico(cands) or (cands[0] if cands else None)
        if not escolhido:
            print(f"- {nome}: nenhum candidato")
            continue
        d = na.coletar_dados_candidato(escolhido, tipo)
        total += len(d["palavras_chave"])
        print(f"- {nome} -> {escolhido.get('titulo')}")
        print(f"    gêneros: {d['generos']}")
        print(f"    palavras-chave: {d['palavras_chave']}")
        if d["erros"]:
            print(f"    erros: {d['erros']}")
    except Exception as erro:
        print(f"- {nome}: ERRO {erro!r}")

print("\n== Pesquisa em várias fontes ==")
fontes = [na.FONTE_OPENLIBRARY]
chaves = na.chaves_de_api()
if chaves:
    fontes.append(na.FONTE_TMDB)
    print("Teste da chave do TMDB:", na.testar_chave_tmdb(chaves[na.FONTE_TMDB]))
    cands, _ = na.buscar_em_fontes("Frieren", "", [na.FONTE_TMDB], chaves)
    if cands:
        d = na._FONTES_IMPL[na.FONTE_TMDB][1](cands[0], "", chaves)
        print(f"- Frieren [tmdb] diretor={d['diretor']} estúdio={d['estudio'][:3]} elenco={d['participantes'][:3]}")
else:
    print("(sem TMDB_API_KEY: TMDB não testado)")

for nome, tipo in CASOS:
    cands, erros = na.buscar_em_fontes(nome, tipo, fontes, chaves)
    for fonte in fontes:
        c = next((c for c in cands if c["fonte"] == fonte), None)
        if not c:
            print(f"- {nome} [{fonte}]: nada {erros.get(fonte, '')}")
            continue
        try:
            d = na.detalhar_candidato(c, tipo, chaves)
            total += len(d["palavras_chave"])
            print(f"- {nome} [{fonte}] -> {c['titulo']}: {d['palavras_chave']}")
        except Exception as erro:
            print(f"- {nome} [{fonte}]: ERRO {erro!r}")

print(f"\nTotal de palavras-chave encontradas: {total}")
sys.exit(0 if total else 1)
