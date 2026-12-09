import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0194
def c2464 : Cut := ⟨2464,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(349961396388064,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2464 : AnnotatedLeaf := [⟨⟨41433552417570857,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19762316809587293,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10861724810769785,[0, 9, 2, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t2464 : CornerProof.Search := .done
def c2465 : Cut := ⟨2465,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2465 : AnnotatedLeaf := [⟨⟨17810886768854709,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46859597772789497,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7387109496283729,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2465 : CornerProof.Search := .done
def c2481 : Cut := ⟨2481,[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2481 : AnnotatedLeaf := [⟨⟨11717972868012177,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6548715419097656,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53790905750818101,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2481 : CornerProof.Search := .done
def c2482 : Cut := ⟨2482,[(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2482 : AnnotatedLeaf := [⟨⟨33733429742771508,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33149960812987143,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨5174203482169284,[4, 7, 12, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t2482 : CornerProof.Search := .done
def c2483 : Cut := ⟨2483,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2483 : AnnotatedLeaf := [⟨⟨6603960895582625,[4, 7, 12, 9, 5, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨3145604443917121,[4, 7, 12, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨62308028698428189,[4, 7, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t2483 : CornerProof.Search := .done
def c2489 : Cut := ⟨2489,[(4716158501352293,5895198126690366),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f2489 : AnnotatedLeaf := [⟨⟨24370140737384714,[0, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12649069536944093,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35038383763599128,[4, 7, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t2489 : CornerProof.Search := .done
def c2490 : Cut := ⟨2490,[(0,2358079250676146),(119819901924981706,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-679924198342820,0),(11839963420357033,11974508459224726),(-1359848396685640,0),(3229080932824645,4305441243766194)]⟩
def f2490 : AnnotatedLeaf := [⟨⟨26221429553706622,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28247753375453361,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17588411108767952,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t2490 : CornerProof.Search := .done
def c2491 : Cut := ⟨2491,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f2491 : AnnotatedLeaf := [⟨⟨15630519647941005,[4, 7, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25479615980357520,[4, 7, 0, 9, 8, 5, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30947458409629409,[4, 0, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t2491 : CornerProof.Search := .done
def c2496 : Cut := ⟨2496,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2496 : AnnotatedLeaf := [⟨⟨14437831373062308,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19402798702372837,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38216963962492790,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t2496 : CornerProof.Search := .done
def c2509 : Cut := ⟨2509,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f2509 : AnnotatedLeaf := [⟨⟨1986793888322336,[7, 0, 9, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13111577833575185,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨56959222316030413,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t2509 : CornerProof.Search := .done
def c2520 : Cut := ⟨2520,[(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]⟩
def f2520 : AnnotatedLeaf := [⟨⟨27306555932971831,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨15218076247071525,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨29532961857884579,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩]
def t2520 : CornerProof.Search := .done
def c2521 : Cut := ⟨2521,[(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(807270233206161,1076360310941548)]⟩
def f2521 : AnnotatedLeaf := [⟨⟨11141447252732672,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6968034260391825,[4, 0, 9, 8, 5, 1]⟩,.terminal⟩,⟨⟨53948112524803438,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t2521 : CornerProof.Search := .done
def c2522 : Cut := ⟨2522,[(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6712970488534331,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f2522 : AnnotatedLeaf := [⟨⟨36709979396260702,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨15627813581426691,[0, 9, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19719801060240541,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t2522 : CornerProof.Search := .done
def c2525 : Cut := ⟨2525,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f2525 : AnnotatedLeaf := [⟨⟨17161633273128096,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28092860937135063,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26803099827664776,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2525 : CornerProof.Search := .done
def c2526 : Cut := ⟨2526,[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]⟩
def f2526 : AnnotatedLeaf := [⟨⟨11709384179263608,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27842861942479273,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨32505347916185053,[0, 9, 7, 2, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2526 : CornerProof.Search := .done
def c2534 : Cut := ⟨2534,[(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7196770218936563,-5381801554707744),(7479166181771014,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f2534 : AnnotatedLeaf := [⟨⟨923764088162616,[0, 9, 8, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4008575773775353,[0, 9, 8, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨67125254175989966,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2534 : CornerProof.Search := .done
def c2540 : Cut := ⟨2540,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f2540 : AnnotatedLeaf := [⟨⟨15279616386741271,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10333030162001250,[0, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨46444947489185413,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t2540 : CornerProof.Search := .done
def c2544 : Cut := ⟨2544,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(0,2152720621883097)]⟩
def f2544 : AnnotatedLeaf := [⟨⟨44730176035060419,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨1533731334997031,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25793686667870484,[0, 8, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t2544 : CornerProof.Search := .done
def cuts : List Cut := [c2464,c2465,c2481,c2482,c2483,c2489,c2490,c2491,c2496,c2509,c2520,c2521,c2522,c2525,c2526,c2534,c2540,c2544]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2464,t2464,c2464.box),(f2465,t2465,c2465.box),(f2481,t2481,c2481.box),(f2482,t2482,c2482.box),(f2483,t2483,c2483.box),(f2489,t2489,c2489.box),(f2490,t2490,c2490.box),(f2491,t2491,c2491.box),(f2496,t2496,c2496.box),(f2509,t2509,c2509.box),(f2520,t2520,c2520.box),(f2521,t2521,c2521.box),(f2522,t2522,c2522.box),(f2525,t2525,c2525.box),(f2526,t2526,c2526.box),(f2534,t2534,c2534.box),(f2540,t2540,c2540.box),(f2544,t2544,c2544.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2464 : FifthStrict.CornerKernel.rawCheck f2464 t2464 c2464.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2464 : StrictCut c2464 := physical c2464 f2464 t2464 check2464
theorem check2465 : FifthStrict.CornerKernel.rawCheck f2465 t2465 c2465.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2465 : StrictCut c2465 := physical c2465 f2465 t2465 check2465
theorem check2481 : FifthStrict.CornerKernel.rawCheck f2481 t2481 c2481.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2481 : StrictCut c2481 := physical c2481 f2481 t2481 check2481
theorem check2482 : FifthStrict.CornerKernel.rawCheck f2482 t2482 c2482.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2482 : StrictCut c2482 := physical c2482 f2482 t2482 check2482
theorem check2483 : FifthStrict.CornerKernel.rawCheck f2483 t2483 c2483.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2483 : StrictCut c2483 := physical c2483 f2483 t2483 check2483
theorem check2489 : FifthStrict.CornerKernel.rawCheck f2489 t2489 c2489.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2489 : StrictCut c2489 := physical c2489 f2489 t2489 check2489
theorem check2490 : FifthStrict.CornerKernel.rawCheck f2490 t2490 c2490.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2490 : StrictCut c2490 := physical c2490 f2490 t2490 check2490
theorem check2491 : FifthStrict.CornerKernel.rawCheck f2491 t2491 c2491.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2491 : StrictCut c2491 := physical c2491 f2491 t2491 check2491
theorem check2496 : FifthStrict.CornerKernel.rawCheck f2496 t2496 c2496.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2496 : StrictCut c2496 := physical c2496 f2496 t2496 check2496
theorem check2509 : FifthStrict.CornerKernel.rawCheck f2509 t2509 c2509.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2509 : StrictCut c2509 := physical c2509 f2509 t2509 check2509
theorem check2520 : FifthStrict.CornerKernel.rawCheck f2520 t2520 c2520.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2520 : StrictCut c2520 := physical c2520 f2520 t2520 check2520
theorem check2521 : FifthStrict.CornerKernel.rawCheck f2521 t2521 c2521.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2521 : StrictCut c2521 := physical c2521 f2521 t2521 check2521
theorem check2522 : FifthStrict.CornerKernel.rawCheck f2522 t2522 c2522.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2522 : StrictCut c2522 := physical c2522 f2522 t2522 check2522
theorem check2525 : FifthStrict.CornerKernel.rawCheck f2525 t2525 c2525.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2525 : StrictCut c2525 := physical c2525 f2525 t2525 check2525
theorem check2526 : FifthStrict.CornerKernel.rawCheck f2526 t2526 c2526.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2526 : StrictCut c2526 := physical c2526 f2526 t2526 check2526
theorem check2534 : FifthStrict.CornerKernel.rawCheck f2534 t2534 c2534.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2534 : StrictCut c2534 := physical c2534 f2534 t2534 check2534
theorem check2540 : FifthStrict.CornerKernel.rawCheck f2540 t2540 c2540.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2540 : StrictCut c2540 := physical c2540 f2540 t2540 check2540
theorem check2544 : FifthStrict.CornerKernel.rawCheck f2544 t2544 c2544.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2544 : StrictCut c2544 := physical c2544 f2544 t2544 check2544
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2464
  · exact area2465
  · exact area2481
  · exact area2482
  · exact area2483
  · exact area2489
  · exact area2490
  · exact area2491
  · exact area2496
  · exact area2509
  · exact area2520
  · exact area2521
  · exact area2522
  · exact area2525
  · exact area2526
  · exact area2534
  · exact area2540
  · exact area2544
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0194
