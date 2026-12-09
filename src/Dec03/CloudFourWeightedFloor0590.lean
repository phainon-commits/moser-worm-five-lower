import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0590
def c34296 : Cut := ⟨34296,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6323616826781599),(5099431487571146,5439393586742556),(-9956332876209325,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f34296 : AnnotatedLeaf := [⟨⟨16407997020373839,[0, 9, 5, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨38364469782439137,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9690265254255857,[5, 2, 10, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7594861980859102,[5, 2, 1, 11, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t34296 : CornerProof.Search := .done
def c34302 : Cut := ⟨34302,[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,8159090380113834),(-9776401821304887,-8610882487532389),(4079545190056917,4759469388399736),(-1076360310941549,0)]⟩
def f34302 : AnnotatedLeaf := [⟨⟨23565888757054130,[0, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨18503578401639478,[0, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨24364892614330851,[5, 10, 1, 3, 7, 12, 0, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5623234264903475,[5, 2, 10, 1, 3, 7, 12, 0, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t34302 : CornerProof.Search := .done
def c34303 : Cut := ⟨34303,[(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]⟩
def f34303 : AnnotatedLeaf := [⟨⟨22298855789230799,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23089764048673956,[0, 2, 10, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10945997236999327,[0, 8, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15722976963023852,[2, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t34303 : CornerProof.Search := .done
def c34305 : Cut := ⟨34305,[(65436699206263074,66026219018932111),(88427971900355503,90196531338362613),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7632927629888736),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]⟩
def f34305 : AnnotatedLeaf := [⟨⟨22298855789230799,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23089764048673956,[0, 2, 10, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10945997236999327,[0, 8, 5, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15722976963023852,[2, 1, 3, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t34305 : CornerProof.Search := .done
def c34322 : Cut := ⟨34322,[(0,589519812669036),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f34322 : AnnotatedLeaf := [⟨⟨15810104610221279,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨3912884802102459,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨2736556973339460,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨49598047652264736,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t34322 : CornerProof.Search := .done
def c34325 : Cut := ⟨34325,[(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(8072702332061613,8610882487532388),(10878787173485113,11558711371827932),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f34325 : AnnotatedLeaf := [⟨⟨4969964014088933,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨21883462566634188,[0, 9, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28817090485762442,[0, 9, 2, 8, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16387076971442371,[4, 7, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34325 : CornerProof.Search := .done
def c34359 : Cut := ⟨34359,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(8610882487532388,8879972565267775),(-3399620991714099,-2719696793371279),(9418152720738549,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f34359 : AnnotatedLeaf := [⟨⟨10649028641942389,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9838946506054168,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨35288551481851603,[0, 9, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16281067408079773,[0, 9, 8, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t34359 : CornerProof.Search := .done
def c34368 : Cut := ⟨34368,[(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(5439393586742556,5779355685913965),(6458161865649291,8610882487532388),(-339962099171410,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34368 : AnnotatedLeaf := [⟨⟨10649028641942389,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9838946506054168,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨35288551481851603,[0, 9, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16281067408079773,[0, 9, 8, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t34368 : CornerProof.Search := .done
def c34375 : Cut := ⟨34375,[(5895198126690366,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(-1626256310626950,0)]⟩
def f34375 : AnnotatedLeaf := [⟨⟨28437436100426386,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9008930438437753,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨14389001313851892,[4, 0, 9, 8, 5, 3, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20222226185211903,[0, 9, 8, 5, 3, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t34375 : CornerProof.Search := .done
def c34376 : Cut := ⟨34376,[(5895198126690366,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,3399620991714097),(3767261088295419,4305441243766194),(-339962099171410,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]⟩
def f34376 : AnnotatedLeaf := [⟨⟨21301480040899638,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15571873773593386,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4262440370120902,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨30921799853314008,[0, 8, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t34376 : CornerProof.Search := .done
def c34417 : Cut := ⟨34417,[(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(12378143575827807,12916323731298582),(-2719696793371279,0),(10763603109415485,11032693187150872),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34417 : AnnotatedLeaf := [⟨⟨10192823593998794,[0, 9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26278614001768128,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10704951686633125,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24881204755527887,[0, 8, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34417 : CornerProof.Search := .done
def c34428 : Cut := ⟨34428,[(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7803612254326228,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34428 : AnnotatedLeaf := [⟨⟨11101282155885878,[0, 9, 2, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3184396004333489,[2, 8, 10, 3, 1, 4, 12, 0, 9, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨26463856952796116,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31308058924912450,[2, 8, 10, 1, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t34428 : CornerProof.Search := .done
def c34429 : Cut := ⟨34429,[(56593902016227524,61310060517579817),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(15978218661056259,16318180760227669),(-7130887059987761,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f34429 : AnnotatedLeaf := [⟨⟨9742472278173029,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11342897454546856,[0, 9, 2, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22509899439743369,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28462324865464681,[0, 9, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34429 : CornerProof.Search := .done
def c34436 : Cut := ⟨34436,[(58951981266903670,60131020892241743),(209574293403842542,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f34436 : AnnotatedLeaf := [⟨⟨1483213051320001,[2, 8, 10, 1, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10521192644103017,[2, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨19256381975340611,[2, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40796806367164305,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t34436 : CornerProof.Search := .done
def c34440 : Cut := ⟨34440,[(58951981266903670,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,5779355685913965),(-6996342021120067,-6727251943384680),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f34440 : AnnotatedLeaf := [⟨⟨8224963631143457,[0, 2, 10, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4162928472466553,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨37752065405192902,[0, 9, 2, 10, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21917636529125022,[0, 7, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34440 : CornerProof.Search := .done
def c34443 : Cut := ⟨34443,[(60720540704910780,61310060517579817),(213995691998860318,214437831858362095),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-6398446296318180,-5381801554707744),(6799241983428195,7479166181771014),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f34443 : AnnotatedLeaf := [⟨⟨8224963631143457,[0, 2, 10, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4162928472466553,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨37752065405192902,[0, 9, 2, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21917636529125022,[0, 7, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34443 : CornerProof.Search := .done
def c34444 : Cut := ⟨34444,[(61015300611245298,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f34444 : AnnotatedLeaf := [⟨⟨1483213051320001,[2, 8, 10, 1, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10521192644103017,[2, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨19256381975340611,[2, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40796806367164305,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34444 : CornerProof.Search := .done
def c34453 : Cut := ⟨34453,[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(2652839157010665,3537118876014220),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def f34453 : AnnotatedLeaf := [⟨⟨18638651316915875,[0, 7, 8, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨17026685612453715,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13132612526138767,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨23259644582419577,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def t34453 : CornerProof.Search := .done
def cuts : List Cut := [c34296,c34302,c34303,c34305,c34322,c34325,c34359,c34368,c34375,c34376,c34417,c34428,c34429,c34436,c34440,c34443,c34444,c34453]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34296,t34296,c34296.box),(f34302,t34302,c34302.box),(f34303,t34303,c34303.box),(f34305,t34305,c34305.box),(f34322,t34322,c34322.box),(f34325,t34325,c34325.box),(f34359,t34359,c34359.box),(f34368,t34368,c34368.box),(f34375,t34375,c34375.box),(f34376,t34376,c34376.box),(f34417,t34417,c34417.box),(f34428,t34428,c34428.box),(f34429,t34429,c34429.box),(f34436,t34436,c34436.box),(f34440,t34440,c34440.box),(f34443,t34443,c34443.box),(f34444,t34444,c34444.box),(f34453,t34453,c34453.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34296 : FifthStrict.CornerKernel.rawCheck f34296 t34296 c34296.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34296 : StrictCut c34296 := physical c34296 f34296 t34296 check34296
theorem check34302 : FifthStrict.CornerKernel.rawCheck f34302 t34302 c34302.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34302 : StrictCut c34302 := physical c34302 f34302 t34302 check34302
theorem check34303 : FifthStrict.CornerKernel.rawCheck f34303 t34303 c34303.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34303 : StrictCut c34303 := physical c34303 f34303 t34303 check34303
theorem check34305 : FifthStrict.CornerKernel.rawCheck f34305 t34305 c34305.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34305 : StrictCut c34305 := physical c34305 f34305 t34305 check34305
theorem check34322 : FifthStrict.CornerKernel.rawCheck f34322 t34322 c34322.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34322 : StrictCut c34322 := physical c34322 f34322 t34322 check34322
theorem check34325 : FifthStrict.CornerKernel.rawCheck f34325 t34325 c34325.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34325 : StrictCut c34325 := physical c34325 f34325 t34325 check34325
theorem check34359 : FifthStrict.CornerKernel.rawCheck f34359 t34359 c34359.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34359 : StrictCut c34359 := physical c34359 f34359 t34359 check34359
theorem check34368 : FifthStrict.CornerKernel.rawCheck f34368 t34368 c34368.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34368 : StrictCut c34368 := physical c34368 f34368 t34368 check34368
theorem check34375 : FifthStrict.CornerKernel.rawCheck f34375 t34375 c34375.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34375 : StrictCut c34375 := physical c34375 f34375 t34375 check34375
theorem check34376 : FifthStrict.CornerKernel.rawCheck f34376 t34376 c34376.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34376 : StrictCut c34376 := physical c34376 f34376 t34376 check34376
theorem check34417 : FifthStrict.CornerKernel.rawCheck f34417 t34417 c34417.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34417 : StrictCut c34417 := physical c34417 f34417 t34417 check34417
theorem check34428 : FifthStrict.CornerKernel.rawCheck f34428 t34428 c34428.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34428 : StrictCut c34428 := physical c34428 f34428 t34428 check34428
theorem check34429 : FifthStrict.CornerKernel.rawCheck f34429 t34429 c34429.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34429 : StrictCut c34429 := physical c34429 f34429 t34429 check34429
theorem check34436 : FifthStrict.CornerKernel.rawCheck f34436 t34436 c34436.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34436 : StrictCut c34436 := physical c34436 f34436 t34436 check34436
theorem check34440 : FifthStrict.CornerKernel.rawCheck f34440 t34440 c34440.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34440 : StrictCut c34440 := physical c34440 f34440 t34440 check34440
theorem check34443 : FifthStrict.CornerKernel.rawCheck f34443 t34443 c34443.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34443 : StrictCut c34443 := physical c34443 f34443 t34443 check34443
theorem check34444 : FifthStrict.CornerKernel.rawCheck f34444 t34444 c34444.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34444 : StrictCut c34444 := physical c34444 f34444 t34444 check34444
theorem check34453 : FifthStrict.CornerKernel.rawCheck f34453 t34453 c34453.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34453 : StrictCut c34453 := physical c34453 f34453 t34453 check34453
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34296
  · exact area34302
  · exact area34303
  · exact area34305
  · exact area34322
  · exact area34325
  · exact area34359
  · exact area34368
  · exact area34375
  · exact area34376
  · exact area34417
  · exact area34428
  · exact area34429
  · exact area34436
  · exact area34440
  · exact area34443
  · exact area34444
  · exact area34453
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0590
