import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0517
def c21296 : Cut := ⟨21296,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(0,1359848396685639),(10225422953944710,10763603109415485),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def f21296 : AnnotatedLeaf := [⟨⟨3036755110091310,[0, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18888036687988875,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26411514316434623,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23721287923413126,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t21296 : CornerProof.Search := .done
def c21299 : Cut := ⟨21299,[(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f21299 : AnnotatedLeaf := [⟨⟨1313497816381605,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨24338142889895682,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨38183079595129945,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8222873736520701,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t21299 : CornerProof.Search := .done
def c21311 : Cut := ⟨21311,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21311 : AnnotatedLeaf := [⟨⟨25539572582340689,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6944524540556263,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16151455700582563,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23422041214448420,[0, 9, 8, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t21311 : CornerProof.Search := .done
def c21314 : Cut := ⟨21314,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21314 : AnnotatedLeaf := [⟨⟨20826292294675143,[0, 9, 8, 5, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19407487634136762,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8222815746603190,[0, 9, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23600998362512839,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t21314 : CornerProof.Search := .done
def c21325 : Cut := ⟨21325,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-912196538476519),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21325 : AnnotatedLeaf := [⟨⟨27205729515835178,[0, 7, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2813796736181611,[0, 7, 2, 1, 6]⟩,.terminal⟩,⟨⟨30846151948441698,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨11191915837469448,[0, 7, 8, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t21325 : CornerProof.Search := .done
def c21327 : Cut := ⟨21327,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21327 : AnnotatedLeaf := [⟨⟨27205729515835178,[0, 7, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2813796736181611,[0, 7, 2, 1, 6]⟩,.terminal⟩,⟨⟨30846151948441698,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨11191915837469448,[0, 7, 8, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t21327 : CornerProof.Search := .done
def c21345 : Cut := ⟨21345,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(864972873647823,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21345 : AnnotatedLeaf := [⟨⟨5518891919998435,[0, 9, 2, 3, 11, 6, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4235785113164768,[0, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨22541989208384249,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39760927796380482,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩]
def t21345 : CornerProof.Search := .done
def c21353 : Cut := ⟨21353,[(60131020892241743,60720540704910780),(208690013684838987,209132153544340764),(3537118876014220,7074237752028440),(14278408165199210,16318180760227669),(-6727251943384680,-6458161865649292),(5439393586742556,7906969865774380),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21353 : AnnotatedLeaf := [⟨⟨916119137723162,[2, 8, 10, 1, 6, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22161638674632194,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2497124936618956,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46482711288953622,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t21353 : CornerProof.Search := .done
def c21358 : Cut := ⟨21358,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(4863538454519552,5305678314021330),(15978218661056259,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3059658892542687),(-2018175583015405,-1883630544147711)]⟩
def f21358 : AnnotatedLeaf := [⟨⟨15118068824461046,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22394604861719092,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27236443272691024,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7308477079056772,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21358 : CornerProof.Search := .done
def c21367 : Cut := ⟨21367,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21367 : AnnotatedLeaf := [⟨⟨16187734449207510,[0, 9, 7, 2, 3, 11, 5, 6, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨1105048167405256,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20436752502922761,[0, 2, 3, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34328058918392407,[0, 9, 2, 10, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21367 : CornerProof.Search := .done
def c21371 : Cut := ⟨21371,[(62489100142917890,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6835429487298029,-5381801554707744),(7479166181771014,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f21371 : AnnotatedLeaf := [⟨⟨316612060686788,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1082373444024046,[0, 9, 8, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5082188019170889,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨65576420514046211,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21371 : CornerProof.Search := .done
def c21374 : Cut := ⟨21374,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f21374 : AnnotatedLeaf := [⟨⟨9794248541793041,[0, 9, 7, 2, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨3949227698173835,[8, 10, 3, 4, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34163559031579251,[0, 9, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24150558766381807,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t21374 : CornerProof.Search := .done
def c21399 : Cut := ⟨21399,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f21399 : AnnotatedLeaf := [⟨⟨10897417232078055,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨18981568074680415,[7, 12, 0, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨15269968307245157,[0, 9, 8, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26908640423924308,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t21399 : CornerProof.Search := .done
def c21401 : Cut := ⟨21401,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(8072702332061613,8610882487532388),(5099431487571146,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f21401 : AnnotatedLeaf := [⟨⟨22633829710462132,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10269656444793615,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11004635401184384,[0, 9, 8, 2, 5, 10, 1, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨28149472481487803,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t21401 : CornerProof.Search := .done
def c21433 : Cut := ⟨21433,[(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(1076360310941548,3229080932824645)]⟩
def f21433 : AnnotatedLeaf := [⟨⟨7425773360071957,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18837888402702924,[0, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨1424659122462375,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨44369273152690678,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t21433 : CornerProof.Search := .done
def c21434 : Cut := ⟨21434,[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(8072702332061613,8610882487532388),(4079545190056917,4759469388399736),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f21434 : AnnotatedLeaf := [⟨⟨22633829710462132,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10269656444793615,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11004635401184384,[0, 9, 8, 2, 5, 10, 1, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨28149472481487803,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t21434 : CornerProof.Search := .done
def c21436 : Cut := ⟨21436,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(9687242798473936,10763603109415485),(10878787173485113,17678029156913308),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f21436 : AnnotatedLeaf := [⟨⟨9055952774348707,[0, 9, 2, 1, 3, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6489989632878249,[0, 9, 8, 10, 1, 3, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13672499870127488,[0, 2, 10, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨42839151760573490,[0, 9, 8, 5, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t21436 : CornerProof.Search := .done
def c21452 : Cut := ⟨21452,[(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f21452 : AnnotatedLeaf := [⟨⟨9893928611977946,[0, 9, 2, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨25150120933138740,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23754438260304925,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13259106232506323,[0, 9, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t21452 : CornerProof.Search := .done
def cuts : List Cut := [c21296,c21299,c21311,c21314,c21325,c21327,c21345,c21353,c21358,c21367,c21371,c21374,c21399,c21401,c21433,c21434,c21436,c21452]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21296,t21296,c21296.box),(f21299,t21299,c21299.box),(f21311,t21311,c21311.box),(f21314,t21314,c21314.box),(f21325,t21325,c21325.box),(f21327,t21327,c21327.box),(f21345,t21345,c21345.box),(f21353,t21353,c21353.box),(f21358,t21358,c21358.box),(f21367,t21367,c21367.box),(f21371,t21371,c21371.box),(f21374,t21374,c21374.box),(f21399,t21399,c21399.box),(f21401,t21401,c21401.box),(f21433,t21433,c21433.box),(f21434,t21434,c21434.box),(f21436,t21436,c21436.box),(f21452,t21452,c21452.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21296 : FifthStrict.CornerKernel.rawCheck f21296 t21296 c21296.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21296 : StrictCut c21296 := physical c21296 f21296 t21296 check21296
theorem check21299 : FifthStrict.CornerKernel.rawCheck f21299 t21299 c21299.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21299 : StrictCut c21299 := physical c21299 f21299 t21299 check21299
theorem check21311 : FifthStrict.CornerKernel.rawCheck f21311 t21311 c21311.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21311 : StrictCut c21311 := physical c21311 f21311 t21311 check21311
theorem check21314 : FifthStrict.CornerKernel.rawCheck f21314 t21314 c21314.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21314 : StrictCut c21314 := physical c21314 f21314 t21314 check21314
theorem check21325 : FifthStrict.CornerKernel.rawCheck f21325 t21325 c21325.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21325 : StrictCut c21325 := physical c21325 f21325 t21325 check21325
theorem check21327 : FifthStrict.CornerKernel.rawCheck f21327 t21327 c21327.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21327 : StrictCut c21327 := physical c21327 f21327 t21327 check21327
theorem check21345 : FifthStrict.CornerKernel.rawCheck f21345 t21345 c21345.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21345 : StrictCut c21345 := physical c21345 f21345 t21345 check21345
theorem check21353 : FifthStrict.CornerKernel.rawCheck f21353 t21353 c21353.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21353 : StrictCut c21353 := physical c21353 f21353 t21353 check21353
theorem check21358 : FifthStrict.CornerKernel.rawCheck f21358 t21358 c21358.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21358 : StrictCut c21358 := physical c21358 f21358 t21358 check21358
theorem check21367 : FifthStrict.CornerKernel.rawCheck f21367 t21367 c21367.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21367 : StrictCut c21367 := physical c21367 f21367 t21367 check21367
theorem check21371 : FifthStrict.CornerKernel.rawCheck f21371 t21371 c21371.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21371 : StrictCut c21371 := physical c21371 f21371 t21371 check21371
theorem check21374 : FifthStrict.CornerKernel.rawCheck f21374 t21374 c21374.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21374 : StrictCut c21374 := physical c21374 f21374 t21374 check21374
theorem check21399 : FifthStrict.CornerKernel.rawCheck f21399 t21399 c21399.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21399 : StrictCut c21399 := physical c21399 f21399 t21399 check21399
theorem check21401 : FifthStrict.CornerKernel.rawCheck f21401 t21401 c21401.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21401 : StrictCut c21401 := physical c21401 f21401 t21401 check21401
theorem check21433 : FifthStrict.CornerKernel.rawCheck f21433 t21433 c21433.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21433 : StrictCut c21433 := physical c21433 f21433 t21433 check21433
theorem check21434 : FifthStrict.CornerKernel.rawCheck f21434 t21434 c21434.box = true := check_of_batch batchCheckOK 15 rfl
theorem area21434 : StrictCut c21434 := physical c21434 f21434 t21434 check21434
theorem check21436 : FifthStrict.CornerKernel.rawCheck f21436 t21436 c21436.box = true := check_of_batch batchCheckOK 16 rfl
theorem area21436 : StrictCut c21436 := physical c21436 f21436 t21436 check21436
theorem check21452 : FifthStrict.CornerKernel.rawCheck f21452 t21452 c21452.box = true := check_of_batch batchCheckOK 17 rfl
theorem area21452 : StrictCut c21452 := physical c21452 f21452 t21452 check21452
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21296
  · exact area21299
  · exact area21311
  · exact area21314
  · exact area21325
  · exact area21327
  · exact area21345
  · exact area21353
  · exact area21358
  · exact area21367
  · exact area21371
  · exact area21374
  · exact area21399
  · exact area21401
  · exact area21433
  · exact area21434
  · exact area21436
  · exact area21452
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0517
