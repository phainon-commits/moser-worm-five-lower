import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0326
def c26437 : Cut := ⟨26437,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]⟩
def f26437 : AnnotatedLeaf := [⟨⟨31088023072786211,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24364788419049976,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16604782546091747,[12, 0, 8, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t26437 : CornerProof.Search := .done
def c26458 : Cut := ⟨26458,[(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26458 : AnnotatedLeaf := [⟨⟨24654109267137052,[8, 5, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12770912371221172,[8, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34632572399569711,[2, 10, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26458 : CornerProof.Search := .done
def c26462 : Cut := ⟨26462,[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26462 : AnnotatedLeaf := [⟨⟨17657423026890267,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38140949143346117,[4, 0, 9, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16259221867691550,[2, 3, 1, 6, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t26462 : CornerProof.Search := .done
def c26466 : Cut := ⟨26466,[(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26466 : AnnotatedLeaf := [⟨⟨1876587923136819,[0, 8, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨51700905860225468,[0, 2, 3, 4]⟩,.terminal⟩,⟨⟨18480100254565648,[0, 8, 3, 1, 4]⟩,.terminal⟩]
def t26466 : CornerProof.Search := .done
def c26472 : Cut := ⟨26472,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26472 : AnnotatedLeaf := [⟨⟨8227301027151558,[2, 8, 3, 1, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5826490146621953,[0, 7, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨58003802864154423,[2, 8, 10, 1, 6, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t26472 : CornerProof.Search := .done
def c26481 : Cut := ⟨26481,[(2358079250676146,4716158501352293),(120262041784483484,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f26481 : AnnotatedLeaf := [⟨⟨26031913777735480,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29850706778530737,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨16174973481661718,[0, 8, 5, 1, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t26481 : CornerProof.Search := .done
def c26484 : Cut := ⟨26484,[(4716158501352293,9432317002704587),(116724922908469264,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(10763603109415485,15069044353181679),(0,2719696793371278),(5381801554707742,6458161865649291)]⟩
def f26484 : AnnotatedLeaf := [⟨⟨7989532015871156,[0, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41987087428436808,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22080974593619970,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26484 : CornerProof.Search := .done
def c26508 : Cut := ⟨26508,[(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6823388663334291,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f26508 : AnnotatedLeaf := [⟨⟨26069660139528185,[0, 9, 2, 10, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13330226573347480,[0, 9, 7, 8, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32657707325052269,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26508 : CornerProof.Search := .done
def c26520 : Cut := ⟨26520,[(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11520041393771502),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194)]⟩
def f26520 : AnnotatedLeaf := [⟨⟨13019507323657133,[0, 5, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨25428724656049887,[0, 2, 10, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33609362058220914,[4, 0, 8, 3, 11, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t26520 : CornerProof.Search := .done
def c26522 : Cut := ⟨26522,[(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f26522 : AnnotatedLeaf := [⟨⟨18314597147600237,[0, 9, 2, 3, 10, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨20292155053806762,[0, 9, 2, 10, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33450841836520936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t26522 : CornerProof.Search := .done
def c26524 : Cut := ⟨26524,[(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11483759674597465),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194)]⟩
def f26524 : AnnotatedLeaf := [⟨⟨6404374258406897,[0, 9, 2, 1, 3, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35829411998936358,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29823807780584679,[0, 8, 1, 3, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t26524 : CornerProof.Search := .done
def c26547 : Cut := ⟨26547,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]⟩
def f26547 : AnnotatedLeaf := [⟨⟨35693703302317640,[0, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨27076844510667792,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨9287046224942502,[4, 0, 8, 5, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t26547 : CornerProof.Search := .done
def c26551 : Cut := ⟨26551,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26551 : AnnotatedLeaf := [⟨⟨4271067397780566,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29022557267807003,[2, 7, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨38763969372340365,[2, 7, 1, 5, 12, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t26551 : CornerProof.Search := .done
def c26557 : Cut := ⟨26557,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26557 : AnnotatedLeaf := [⟨⟨30265678277880150,[5, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20469856790866854,[9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨21322058969180930,[0, 6, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t26557 : CornerProof.Search := .done
def c26617 : Cut := ⟨26617,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f26617 : AnnotatedLeaf := [⟨⟨35037850214135021,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26694467861868955,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10325275961923959,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26617 : CornerProof.Search := .done
def c26648 : Cut := ⟨26648,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26648 : AnnotatedLeaf := [⟨⟨34576043433219738,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11826359883351395,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25655190721356801,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩]
def t26648 : CornerProof.Search := .done
def c26674 : Cut := ⟨26674,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,1076360310941548)]⟩
def f26674 : AnnotatedLeaf := [⟨⟨15391564287596626,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29403019130922310,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27263010619408999,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t26674 : CornerProof.Search := .done
def c26675 : Cut := ⟨26675,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3453876126641007),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f26675 : AnnotatedLeaf := [⟨⟨7972751315429198,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨28760040831237951,[2, 7, 1, 8, 5, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35324801891260786,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t26675 : CornerProof.Search := .done
def cuts : List Cut := [c26437,c26458,c26462,c26466,c26472,c26481,c26484,c26508,c26520,c26522,c26524,c26547,c26551,c26557,c26617,c26648,c26674,c26675]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26437,t26437,c26437.box),(f26458,t26458,c26458.box),(f26462,t26462,c26462.box),(f26466,t26466,c26466.box),(f26472,t26472,c26472.box),(f26481,t26481,c26481.box),(f26484,t26484,c26484.box),(f26508,t26508,c26508.box),(f26520,t26520,c26520.box),(f26522,t26522,c26522.box),(f26524,t26524,c26524.box),(f26547,t26547,c26547.box),(f26551,t26551,c26551.box),(f26557,t26557,c26557.box),(f26617,t26617,c26617.box),(f26648,t26648,c26648.box),(f26674,t26674,c26674.box),(f26675,t26675,c26675.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26437 : FifthStrict.CornerKernel.rawCheck f26437 t26437 c26437.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26437 : StrictCut c26437 := physical c26437 f26437 t26437 check26437
theorem check26458 : FifthStrict.CornerKernel.rawCheck f26458 t26458 c26458.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26458 : StrictCut c26458 := physical c26458 f26458 t26458 check26458
theorem check26462 : FifthStrict.CornerKernel.rawCheck f26462 t26462 c26462.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26462 : StrictCut c26462 := physical c26462 f26462 t26462 check26462
theorem check26466 : FifthStrict.CornerKernel.rawCheck f26466 t26466 c26466.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26466 : StrictCut c26466 := physical c26466 f26466 t26466 check26466
theorem check26472 : FifthStrict.CornerKernel.rawCheck f26472 t26472 c26472.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26472 : StrictCut c26472 := physical c26472 f26472 t26472 check26472
theorem check26481 : FifthStrict.CornerKernel.rawCheck f26481 t26481 c26481.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26481 : StrictCut c26481 := physical c26481 f26481 t26481 check26481
theorem check26484 : FifthStrict.CornerKernel.rawCheck f26484 t26484 c26484.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26484 : StrictCut c26484 := physical c26484 f26484 t26484 check26484
theorem check26508 : FifthStrict.CornerKernel.rawCheck f26508 t26508 c26508.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26508 : StrictCut c26508 := physical c26508 f26508 t26508 check26508
theorem check26520 : FifthStrict.CornerKernel.rawCheck f26520 t26520 c26520.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26520 : StrictCut c26520 := physical c26520 f26520 t26520 check26520
theorem check26522 : FifthStrict.CornerKernel.rawCheck f26522 t26522 c26522.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26522 : StrictCut c26522 := physical c26522 f26522 t26522 check26522
theorem check26524 : FifthStrict.CornerKernel.rawCheck f26524 t26524 c26524.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26524 : StrictCut c26524 := physical c26524 f26524 t26524 check26524
theorem check26547 : FifthStrict.CornerKernel.rawCheck f26547 t26547 c26547.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26547 : StrictCut c26547 := physical c26547 f26547 t26547 check26547
theorem check26551 : FifthStrict.CornerKernel.rawCheck f26551 t26551 c26551.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26551 : StrictCut c26551 := physical c26551 f26551 t26551 check26551
theorem check26557 : FifthStrict.CornerKernel.rawCheck f26557 t26557 c26557.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26557 : StrictCut c26557 := physical c26557 f26557 t26557 check26557
theorem check26617 : FifthStrict.CornerKernel.rawCheck f26617 t26617 c26617.box = true := check_of_batch batchCheckOK 14 rfl
theorem area26617 : StrictCut c26617 := physical c26617 f26617 t26617 check26617
theorem check26648 : FifthStrict.CornerKernel.rawCheck f26648 t26648 c26648.box = true := check_of_batch batchCheckOK 15 rfl
theorem area26648 : StrictCut c26648 := physical c26648 f26648 t26648 check26648
theorem check26674 : FifthStrict.CornerKernel.rawCheck f26674 t26674 c26674.box = true := check_of_batch batchCheckOK 16 rfl
theorem area26674 : StrictCut c26674 := physical c26674 f26674 t26674 check26674
theorem check26675 : FifthStrict.CornerKernel.rawCheck f26675 t26675 c26675.box = true := check_of_batch batchCheckOK 17 rfl
theorem area26675 : StrictCut c26675 := physical c26675 f26675 t26675 check26675
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26437
  · exact area26458
  · exact area26462
  · exact area26466
  · exact area26472
  · exact area26481
  · exact area26484
  · exact area26508
  · exact area26520
  · exact area26522
  · exact area26524
  · exact area26547
  · exact area26551
  · exact area26557
  · exact area26617
  · exact area26648
  · exact area26674
  · exact area26675
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0326
