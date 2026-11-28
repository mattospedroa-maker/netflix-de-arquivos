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
