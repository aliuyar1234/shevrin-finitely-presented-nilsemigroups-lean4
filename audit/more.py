from lookup import *
qs2={'leftfull':'https://huggingface.co/datasets/Left-To-Solve/open-problems/resolve/main/data/open-problems.parquet','leftfeed':'https://lefttosolve.com/status','zenlate':'https://zenodo.org/api/records?q=%22nilsemigroups%22&size=10','zenivan':'https://zenodo.org/api/records?q=%22Ivanov-Pogodaev%22&size=10','zenindex':'https://zenodo.org/api/records?q=%22nil+index%22&size=10','crosshe':'https://api.crossref.org/works?'+urlencode({'query.title':'infinite finitely presented semigroup identity square zero nilsemigroup','filter':'from-pub-date:2024-01-01','rows':60,'select':'DOI,title'})}
for n,t in enumerate(['nilsemigroup','nilsemigroups','Shevrin','Ivanov Pogodaev','finitely presented semigroup','square zero semigroup']):
 qs2[f'pal{n}']='https://data.palomar-registry.org/api/v1/results?'+urlencode({'q':t})
with ThreadPoolExecutor(5) as ex: list(ex.map(read,qs2.items()))
