from urllib.request import Request,urlopen
from urllib.parse import quote,urlencode
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import time, json
from datetime import datetime,timezone
out=Path(__file__).parent
qs={
'palomar':'https://palomar-registry.org/',
'palomar_search':'https://palomar-registry.org/?q=nilsemigroup',
'left':'https://lefttosolve.com/?q=nilsemigroup',
'leftcatalog':'https://huggingface.co/api/datasets/Left-To-Solve/open-problems/tree/main',
'nilradical':'https://nilradical.ai/',
'formal':'https://api.github.com/repos/google-deepmind/formal-conjectures/git/trees/main?recursive=1',
'ghrep':'https://api.github.com/search/repositories?'+urlencode({'q':'"nilsemigroup" in:name,description,readme','per_page':60}),
'ghissues':'https://api.github.com/search/issues?'+urlencode({'q':'"nilsemigroup"','per_page':60}),
'ghcommits':'https://api.github.com/search/commits?'+urlencode({'q':'"nilsemigroup"','per_page':60}),
'zenex':'https://zenodo.org/api/records?'+urlencode({'q':'"nilsemigroups" OR "nilsemigroup" OR "nil-semigroup" OR "Shevrin" OR "Ivanov-Pogodaev"','size':80}),
'dataex':'https://api.datacite.org/dois?'+urlencode({'query':'"nilsemigroups" OR "nilsemigroup" OR "nil-semigroup" OR "Shevrin" OR "Ivanov-Pogodaev"','page[size]':100}),
'openalexex':'https://api.openalex.org/works?'+urlencode({'search':'"finitely presented" AND ("nilsemigroup" OR "nil-semigroup" OR "nilsemigroups")','per-page':100,'select':'id,display_name,doi,publication_year'}),
'zbmathex':'https://api.zbmath.org/v1/document/_search?'+urlencode({'search_string':'(ti:nilsemigroup* | au:ivanov-pogodaev*)','results_per_page':100}),
'crossrefex':'https://api.crossref.org/works?'+urlencode({'query.bibliographic':'ivanov-pogodaev nilsemigroup identity finitely presented semigroup','rows':60,'select':'DOI,title'}),
'arxivex':'https://export.arxiv.org/api/query?'+urlencode({'search_query':'(all:nilsemigroup OR all:nilsemigroups OR all:"nil-semigroup" OR au:"Ivanov-Pogodaev" OR all:"Shevrin") AND submittedDate:[202401010000 TO 202612172359]','max_results':100}),
'original':'https://arxiv.org/pdf/2206.11031',
'english':'https://link.springer.com/article/10.1007/s10469-025-09803-3',
'he':'https://zenodo.org/api/records/24776554'
}
def read(pair):
 name,url=pair
 item={'name':name,'url':url,'accessed':datetime.now(timezone.utc).isoformat()}
 try:
  with urlopen(Request(url,headers={'User-Agent':'Lane292-Mathematics/1.0'}),timeout=25) as r:
   b=r.read(); item.update(status=r.status,bytes=len(b));(out/(name+'.raw')).write_bytes(b)
 except Exception as e:item.update(error=str(e))
 print(name,item.get('status',item.get('error')),item.get('bytes'),flush=True)
 with (out/'requests.jsonl').open('a') as f:f.write(json.dumps(item)+'\n')
if __name__=='__main__':
 with ThreadPoolExecutor(5) as ex: list(ex.map(read,qs.items()))
