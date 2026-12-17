from lookup import *
queue={}
for i,q in enumerate(['"nilsemigroup" "unbounded" in:readme','"nil-semigroup" "unbounded" in:readme','"nil index" "Shevrin" in:readme','"finitely presented" "nilsemigroups" in:readme']):
 queue[f'ub_gh{i}']='https://api.github.com/search/repositories?'+urlencode({'q':q,'per_page':60})
for i,q in enumerate(['nilsemigroup unbounded','nil semigroup unbounded','nil index','finitely presented nil']):
 queue[f'ub_pal{i}']='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':q})
queue['ub_openalex']='https://api.openalex.org/works?'+urlencode({'search':'"finitely presented" AND ("nilsemigroup" OR "nil-semigroup" OR "nilsemigroups" OR "nil semigroup") AND ("unbounded" OR "exponent" OR "index")','per-page':100,'select':'id,display_name,doi,publication_year'})
queue['ub_crossref']='https://api.crossref.org/works?'+urlencode({'query.title':'infinite finitely presented nilsemigroup unbounded nil index','rows':60,'select':'DOI,title'})
queue['ub_zb']='https://api.zbmath.org/v1/document/_search?'+urlencode({'search_string':'(ti:"nilsemigroup" | ti:"nil-semigroup" | ti:"nil semigroup") & (any:unbounded | any:exponent | any:index | any:"finitely presented")','results_per_page':100})
queue['ub_dc']='https://api.datacite.org/dois?'+urlencode({'query':'("nilsemigroup" OR "nil-semigroup" OR "nil semigroup" OR "nilsemigroups") AND (unbounded OR index OR exponent OR "finitely presented")','page[size]':100})
queue['ub_zen']='https://zenodo.org/api/records?'+urlencode({'q':'"nilsemigroup" AND "unbounded"','size':20})
queue['ub_zen2']='https://zenodo.org/api/records?'+urlencode({'q':'"nil semigroup"','size':30})
queue['ub_arx']='https://export.arxiv.org/api/query?'+urlencode({'search_query':'(all:"nil semigroup" OR all:"nil-semigroup" OR all:nilsemigroup OR all:nilsemigroups OR all:"nil index") AND submittedDate:[202401010000 TO 202612172359]','max_results':100})
with ThreadPoolExecutor(5) as ex: list(ex.map(read,queue.items()))
