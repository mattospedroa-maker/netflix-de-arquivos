"""Diagnóstico: o que a Wikipédia devolve para nomes de anime e como pontua."""
import importlib.util, os, time
RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location("na", os.path.join(RAIZ, "netflix_arquivos.py"))
na = importlib.util.module_from_spec(spec); spec.loader.exec_module(na)
for nome in ["Naruto", "Death Note", "One Piece", "Attack on Titan", "Shingeki no Kyojin", "Fullmetal Alchemist"]:
    for tipo in ["Anime", "Série", ""]:
        time.sleep(1.5)
        try:
            cands = na.buscar_candidatos(nome, tipo)
        except Exception as e:
            print(nome, tipo, "ERRO", e); continue
        esc = na.escolher_automatico(cands)
        print(f"\n## {nome} [{tipo or 'sem tipo'}] -> auto: {esc['titulo'] if esc else None}")
        for c in cands:
            print(f"   {c['pontos']:5.1f}  {c['titulo']!r:45} {c['descricao']!r}")


# TMDB (opção escolhida para animes): só roda se houver chave.
chaves = na.chaves_de_api()
if not chaves:
    print("\n(TMDB: sem chave no ambiente, pulando)")
else:
    for nome in ["Death Note", "Fullmetal Alchemist", "Shingeki no Kyojin", "Naruto", "Frieren", "Ousama Ranking", "Interstellar"]:
        try:
            cands = na.buscar_tmdb_pontuado(nome, "Anime", chaves)
            esc = na.escolher_automatico(cands) or (cands[0] if cands else None)
            print(f"\n## TMDB {nome} -> {esc and (esc['titulo'], esc['ano'], esc['media_type'])}")
            for c in cands:
                print(f"   {c['pontos']:5.1f}  {c['titulo']!r:40} {c['ano']} {c['media_type']} anime={na.eh_anime_tmdb(c)}")
            if esc:
                d = na.detalhar_candidato(esc, "Anime", chaves)
                print("   diretor:", d["diretor"][:3], "| elenco:", d["participantes"][:4], "| estúdio:", d["estudio"][:2], "| sinopse:", bool(d["sinopse"]))
                print("   gêneros:", d["generos"], "| palavras:", d["palavras_chave"])
        except Exception as e:
            print("TMDB", nome, "ERRO", e)

    if chaves:
        for pid in (na._NOMES_LATINOS_TMDB or {}):
            print("   pessoa", pid, "->", na._NOMES_LATINOS_TMDB[pid])
