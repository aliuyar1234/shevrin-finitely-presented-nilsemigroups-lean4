from lookup import *
queue={}
for i,q in enumerate(['"Ivanov-Pogodaev" semigroup in:readme','"Shevrin" "Sapir" in:readme','"nil-semigroup" in:readme','"finitely presented semigroup" "square" in:readme','"nilsemigroups" in:readme']):
 queue[f'ghplus{i}']='https://api.github.com/search/repositories?'+urlencode({'q':q,'per_page':60})
queue['talk']='https://www.mathnet.ru/php/seminars.phtml?option_lang=rus&presentid=33714'
queue['later']='https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=10276&wshow=paper'
queue['ghformal']='https://codeload.github.com/google-deepmind/formal-conjectures/tar.gz/refs/heads/main'
queue['arxivan']='https://export.arxiv.org/api/query?'+urlencode({'search_query':'au:"Ivanov-Pogodaev"','max_results':100})
queue['arxivnil']='https://export.arxiv.org/api/query?'+urlencode({'search_query':'(ti:"finitely presented" AND abs:semigroup) AND submittedDate:[202401010000 TO 202612172359]','max_results':100})
with ThreadPoolExecutor(4) as ex: list(ex.map(read,queue.items()))
