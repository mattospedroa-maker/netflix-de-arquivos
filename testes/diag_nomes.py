import json, os, sys, urllib.parse, urllib.request
sys.path.insert(0, ".")
K = os.environ["TMDB_API_KEY"]
def get(c, **p):
    p["api_key"] = K
    return json.load(urllib.request.urlopen("https://api.themoviedb.org/3" + c + "?" + urllib.parse.urlencode(p)))
for q in ("Hunter x Hunter", "Rurouni Kenshin", "Naruto", "Frieren"):
    r = get("/search/multi", query=q, language="pt-BR")["results"][0]
    mt, i = r["media_type"], r["id"]
    print("==", q, mt, i, r.get("name") or r.get("title"))
    for lang in ("pt-BR", "en-US", None):
        kw = {"language": lang} if lang else {}
        d = get(f"/{mt}/{i}", append_to_response="credits,aggregate_credits", **kw)
        cast = d["credits"]["cast"][:5]
        print(" ", lang, "cast:", [(c["name"], c.get("original_name")) for c in cast])
        print(" ", lang, "created_by:", [c["name"] for c in d.get("created_by", [])],
              "crew Director:", [c["name"] for c in d["credits"]["crew"] if c.get("job") == "Director"][:3])
        ag = d.get("aggregate_credits", {}).get("crew", [])
        print(" ", lang, "aggregate directors:", [c["name"] for c in ag if any(j.get("job") in ("Director", "Series Director") for j in c.get("jobs", []))][:3])
    if cast:
        p = get(f"/person/{cast[0]['id']}")
        print("  person:", p["name"], "aka:", p.get("also_known_as", [])[:6])
