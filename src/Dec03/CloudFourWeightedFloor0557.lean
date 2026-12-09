import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0557
def c30869 : Cut := ⟨30869,[(0,4716158501352293),(120262041784483484,134410517288540364),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f30869 : AnnotatedLeaf := [⟨⟨33140049507100008,[0, 9, 8, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15053463844026016,[0, 9, 8, 5, 10, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7971709794964974,[0, 9, 2, 3, 10, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15892370891836936,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30869 : CornerProof.Search := .done
def c30870 : Cut := ⟨30870,[(0,4716158501352293),(113187804032455044,116724922908469264),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(6458161865649291,6727251943384678),(10878787173485113,13598483966856391),(6189071787913903,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f30870 : AnnotatedLeaf := [⟨⟨20389112077406902,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4951818470758302,[0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨9782328126068941,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36934335363693789,[0, 8, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t30870 : CornerProof.Search := .done
def c30878 : Cut := ⟨30878,[(2358079250676146,4716158501352293),(116724922908469264,127336279536511924),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13936822833614109),(0,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f30878 : AnnotatedLeaf := [⟨⟨20845651411178268,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2128279262446184,[0, 9, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23070246096407278,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26013417267896204,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩]
def t30878 : CornerProof.Search := .done
def c30879 : Cut := ⟨30879,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(8610882487532388,9687242798473936),(13598483966856391,14958332363542030),(9687242798473936,10763603109415485),(1359848396685639,4079545190056917),(1614540466412322,2152720621883097)]⟩
def f30879 : AnnotatedLeaf := [⟨⟨14200428751982456,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨995702498940005,[0, 9, 2, 10, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12702296464047278,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨44159166322958195,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30879 : CornerProof.Search := .done
def c30884 : Cut := ⟨30884,[(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(3537118876014220,10611356628042660),(16318180760227669,17678029156913308),(5381801554707742,5919981710178516),(9518938776799473,10878787173485113),(5919981710178516,6458161865649291),(0,5439393586742556),(0,2152720621883097)]⟩
def f30884 : AnnotatedLeaf := [⟨⟨20389112077406902,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4951818470758302,[0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨9782328126068941,[0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36934335363693789,[0, 8, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t30884 : CornerProof.Search := .done
def c30885 : Cut := ⟨30885,[(5895198126690366,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(0,2152720621883097)]⟩
def f30885 : AnnotatedLeaf := [⟨⟨5073482097799008,[0, 2, 5, 10, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨8898583312425515,[0, 8, 5, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17516935001925499,[0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40568593625777912,[0, 2, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30885 : CornerProof.Search := .done
def c30888 : Cut := ⟨30888,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f30888 : AnnotatedLeaf := [⟨⟨9715926404644644,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24227191585295579,[0, 2, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 7 true (.side 5 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10987754828917089,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨27126721219070622,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t30888 : CornerProof.Search := .done
def c30889 : Cut := ⟨30889,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f30889 : AnnotatedLeaf := [⟨⟨32305411007044707,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2462782143185291,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26356274938433633,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10933125949264302,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t30889 : CornerProof.Search := .done
def c30904 : Cut := ⟨30904,[(61310060517579817,62194340236583371),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7130887059987761,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f30904 : AnnotatedLeaf := [⟨⟨13475460252728219,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1484924707408778,[0, 7, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9980263851707666,[0, 7, 2, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47116945226083271,[0, 9, 2, 10, 3, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t30904 : CornerProof.Search := .done
def c30907 : Cut := ⟨30907,[(61310060517579817,63668139768255964),(209574293403842542,210458573122846097),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-5919981710178518),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(3399620991714097,3739583090885507),(-2421810699618486,-2152720621883098)]⟩
def f30907 : AnnotatedLeaf := [⟨⟨16879494069515598,[0, 9, 2, 10, 3, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨3563307112402647,[0, 9, 2, 10, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨42342324593629954,[2, 10, 3, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨9272468262379735,[0, 2, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩]
def t30907 : CornerProof.Search := .done
def c30912 : Cut := ⟨30912,[(62489100142917890,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-9558949296320989,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f30912 : AnnotatedLeaf := [⟨⟨18968457104419163,[0, 9, 7, 8, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17795740947557249,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23971672522619247,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11321723463332275,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30912 : CornerProof.Search := .done
def c30941 : Cut := ⟨30941,[(0,4716158501352293),(120262041784483484,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f30941 : AnnotatedLeaf := [⟨⟨7714230933817670,[0, 8, 12, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨20205797053771255,[0, 8, 5, 12, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15026294744366798,[4, 10, 0, 8, 5, 12, 1, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29111271305972211,[0, 2, 3, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30941 : CornerProof.Search := .done
def c30943 : Cut := ⟨30943,[(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,11732148686429666),(2719696793371278,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]⟩
def f30943 : AnnotatedLeaf := [⟨⟨17908750961844148,[0, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9607616265150648,[0, 5, 10, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17047197510125354,[0, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27494029300807783,[0, 8, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t30943 : CornerProof.Search := .done
def c30961 : Cut := ⟨30961,[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30961 : AnnotatedLeaf := [⟨⟨6377053261339447,[9, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨14870480501495726,[9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨22460370148078241,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28349690127014521,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30961 : CornerProof.Search := .done
def c30962 : Cut := ⟨30962,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-7197430987073890,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30962 : AnnotatedLeaf := [⟨⟨18187648888670383,[4, 0, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8561945004887093,[4, 9, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13006924050125478,[4, 0, 9, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32301076094244980,[2, 10, 1, 4, 6]⟩,.terminal⟩]
def t30962 : CornerProof.Search := .done
def c30963 : Cut := ⟨30963,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f30963 : AnnotatedLeaf := [⟨⟨18417292891629858,[4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨25898730519441895,[2, 7, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17629559922913310,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨10112010703942871,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30963 : CornerProof.Search := .done
def c30965 : Cut := ⟨30965,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f30965 : AnnotatedLeaf := [⟨⟨11940974920541880,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨3376549324415605,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29630159511421371,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 9 .terminal)⟩,⟨⟨27109910281549078,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30965 : CornerProof.Search := .done
def c30967 : Cut := ⟨30967,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f30967 : AnnotatedLeaf := [⟨⟨18369874041196206,[4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10873721092278682,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25184142951313868,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17629855953139177,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t30967 : CornerProof.Search := .done
def cuts : List Cut := [c30869,c30870,c30878,c30879,c30884,c30885,c30888,c30889,c30904,c30907,c30912,c30941,c30943,c30961,c30962,c30963,c30965,c30967]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30869,t30869,c30869.box),(f30870,t30870,c30870.box),(f30878,t30878,c30878.box),(f30879,t30879,c30879.box),(f30884,t30884,c30884.box),(f30885,t30885,c30885.box),(f30888,t30888,c30888.box),(f30889,t30889,c30889.box),(f30904,t30904,c30904.box),(f30907,t30907,c30907.box),(f30912,t30912,c30912.box),(f30941,t30941,c30941.box),(f30943,t30943,c30943.box),(f30961,t30961,c30961.box),(f30962,t30962,c30962.box),(f30963,t30963,c30963.box),(f30965,t30965,c30965.box),(f30967,t30967,c30967.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30869 : FifthStrict.CornerKernel.rawCheck f30869 t30869 c30869.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30869 : StrictCut c30869 := physical c30869 f30869 t30869 check30869
theorem check30870 : FifthStrict.CornerKernel.rawCheck f30870 t30870 c30870.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30870 : StrictCut c30870 := physical c30870 f30870 t30870 check30870
theorem check30878 : FifthStrict.CornerKernel.rawCheck f30878 t30878 c30878.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30878 : StrictCut c30878 := physical c30878 f30878 t30878 check30878
theorem check30879 : FifthStrict.CornerKernel.rawCheck f30879 t30879 c30879.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30879 : StrictCut c30879 := physical c30879 f30879 t30879 check30879
theorem check30884 : FifthStrict.CornerKernel.rawCheck f30884 t30884 c30884.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30884 : StrictCut c30884 := physical c30884 f30884 t30884 check30884
theorem check30885 : FifthStrict.CornerKernel.rawCheck f30885 t30885 c30885.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30885 : StrictCut c30885 := physical c30885 f30885 t30885 check30885
theorem check30888 : FifthStrict.CornerKernel.rawCheck f30888 t30888 c30888.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30888 : StrictCut c30888 := physical c30888 f30888 t30888 check30888
theorem check30889 : FifthStrict.CornerKernel.rawCheck f30889 t30889 c30889.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30889 : StrictCut c30889 := physical c30889 f30889 t30889 check30889
theorem check30904 : FifthStrict.CornerKernel.rawCheck f30904 t30904 c30904.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30904 : StrictCut c30904 := physical c30904 f30904 t30904 check30904
theorem check30907 : FifthStrict.CornerKernel.rawCheck f30907 t30907 c30907.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30907 : StrictCut c30907 := physical c30907 f30907 t30907 check30907
theorem check30912 : FifthStrict.CornerKernel.rawCheck f30912 t30912 c30912.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30912 : StrictCut c30912 := physical c30912 f30912 t30912 check30912
theorem check30941 : FifthStrict.CornerKernel.rawCheck f30941 t30941 c30941.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30941 : StrictCut c30941 := physical c30941 f30941 t30941 check30941
theorem check30943 : FifthStrict.CornerKernel.rawCheck f30943 t30943 c30943.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30943 : StrictCut c30943 := physical c30943 f30943 t30943 check30943
theorem check30961 : FifthStrict.CornerKernel.rawCheck f30961 t30961 c30961.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30961 : StrictCut c30961 := physical c30961 f30961 t30961 check30961
theorem check30962 : FifthStrict.CornerKernel.rawCheck f30962 t30962 c30962.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30962 : StrictCut c30962 := physical c30962 f30962 t30962 check30962
theorem check30963 : FifthStrict.CornerKernel.rawCheck f30963 t30963 c30963.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30963 : StrictCut c30963 := physical c30963 f30963 t30963 check30963
theorem check30965 : FifthStrict.CornerKernel.rawCheck f30965 t30965 c30965.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30965 : StrictCut c30965 := physical c30965 f30965 t30965 check30965
theorem check30967 : FifthStrict.CornerKernel.rawCheck f30967 t30967 c30967.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30967 : StrictCut c30967 := physical c30967 f30967 t30967 check30967
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30869
  · exact area30870
  · exact area30878
  · exact area30879
  · exact area30884
  · exact area30885
  · exact area30888
  · exact area30889
  · exact area30904
  · exact area30907
  · exact area30912
  · exact area30941
  · exact area30943
  · exact area30961
  · exact area30962
  · exact area30963
  · exact area30965
  · exact area30967
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0557
