import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0195
def c2545 : Cut := ⟨2545,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(6458161865649291,8610882487532388),(4759469388399736,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f2545 : AnnotatedLeaf := [⟨⟨1644907482094944,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨46601274493895659,[0, 8, 2, 10, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23811412061937331,[0, 9, 8, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2545 : CornerProof.Search := .done
def c2547 : Cut := ⟨2547,[(0,1179039625338073),(120262041784483484,127336279536511924),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,6727251943384678)]⟩
def f2547 : AnnotatedLeaf := [⟨⟨3869236202744361,[12, 0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨59018103774349798,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9170254060833776,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2547 : CornerProof.Search := .done
def c2548 : Cut := ⟨2548,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4389433737104624,8610882487532388),(0,1359848396685639),(0,1076360310941548)]⟩
def f2548 : AnnotatedLeaf := [⟨⟨43029377755995720,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1937217543048301,[0, 9, 8, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27090998738883913,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t2548 : CornerProof.Search := .done
def c2549 : Cut := ⟨2549,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]⟩
def f2549 : AnnotatedLeaf := [⟨⟨15736342782026760,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17998172076053365,[4, 12, 0, 8, 5, 1, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨38323079179847810,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2549 : CornerProof.Search := .done
def c2555 : Cut := ⟨2555,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,12547115030967048),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f2555 : AnnotatedLeaf := [⟨⟨4791464887693217,[0, 2, 3, 1, 9, 4, 7, 11]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46705023666309814,[0, 2, 12, 1, 9, 4, 7, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20561105483924904,[0, 2, 5, 12, 1, 9, 4, 7, 11]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2555 : CornerProof.Search := .done
def c2556 : Cut := ⟨2556,[(0,9432317002704587),(113187804032455044,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-21757574346970227,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]⟩
def f2556 : AnnotatedLeaf := [⟨⟨14217605697134029,[0, 1, 9, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨12329341201171334,[0, 2, 3, 1, 9, 4, 10, 11]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨45510647139622571,[0, 2, 12, 1, 9, 4, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t2556 : CornerProof.Search := .done
def c2560 : Cut := ⟨2560,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f2560 : AnnotatedLeaf := [⟨⟨24164469845198800,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10319366384846996,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨37573757807882139,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t2560 : CornerProof.Search := .done
def c2576 : Cut := ⟨2576,[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f2576 : AnnotatedLeaf := [⟨⟨26426046793531084,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8692751083286550,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36938796161110301,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2576 : CornerProof.Search := .done
def c2590 : Cut := ⟨2590,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,5747818173523107),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f2590 : AnnotatedLeaf := [⟨⟨17383064530224391,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨42580300778720516,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 9 .terminal)⟩,⟨⟨12094228728983028,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t2590 : CornerProof.Search := .done
def c2595 : Cut := ⟨2595,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f2595 : AnnotatedLeaf := [⟨⟨39619168098996132,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨23303390459529627,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9135035479402175,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2595 : CornerProof.Search := .done
def c2602 : Cut := ⟨2602,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,884279719003555),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,2421810699618484)]⟩
def f2602 : AnnotatedLeaf := [⟨⟨14099590994597810,[2, 1, 11, 8, 5, 12, 9, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 9 true) .terminal .terminal))⟩,⟨⟨8730953929975232,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49227049113354893,[2, 7, 1, 11, 8, 4, 12, 9, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 9 true) .terminal .terminal))⟩]
def t2602 : CornerProof.Search := .done
def c2610 : Cut := ⟨2610,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f2610 : AnnotatedLeaf := [⟨⟨25797256519400624,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22800612055894499,[5, 9, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23459725462632811,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t2610 : CornerProof.Search := .done
def c2612 : Cut := ⟨2612,[(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f2612 : AnnotatedLeaf := [⟨⟨21381544818902249,[4, 12, 9, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨11451980041841322,[7, 1, 11, 8, 5, 12, 9]⟩,.terminal⟩,⟨⟨39224069177184364,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2612 : CornerProof.Search := .done
def c2619 : Cut := ⟨2619,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f2619 : AnnotatedLeaf := [⟨⟨24955745886601926,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13662518019855790,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33439330131470218,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2619 : CornerProof.Search := .done
def c2630 : Cut := ⟨2630,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(0,3537118876014220),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2199356296744444),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f2630 : AnnotatedLeaf := [⟨⟨28759524394461481,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40355036174039735,[0, 9, 6, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2943033469426718,[0, 9, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t2630 : CornerProof.Search := .done
def c2634 : Cut := ⟨2634,[(66026219018932111,66615738831601147),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-2152720621883098,0)]⟩
def f2634 : AnnotatedLeaf := [⟨⟨29317349641112166,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28416270507630708,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨14323973889185061,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2634 : CornerProof.Search := .done
def c2651 : Cut := ⟨2651,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12726557895671879,-11839963420357035),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f2651 : AnnotatedLeaf := [⟨⟨43858556308035579,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1727765140384871,[2, 10, 1, 5, 12, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨26471272589507485,[7, 1, 5, 12, 0, 9]⟩,.terminal⟩]
def t2651 : CornerProof.Search := .done
def c2652 : Cut := ⟨2652,[(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f2652 : AnnotatedLeaf := [⟨⟨20736598583670139,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1325633901798159,[0, 6, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49995361552459636,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2652 : CornerProof.Search := .done
def cuts : List Cut := [c2545,c2547,c2548,c2549,c2555,c2556,c2560,c2576,c2590,c2595,c2602,c2610,c2612,c2619,c2630,c2634,c2651,c2652]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2545,t2545,c2545.box),(f2547,t2547,c2547.box),(f2548,t2548,c2548.box),(f2549,t2549,c2549.box),(f2555,t2555,c2555.box),(f2556,t2556,c2556.box),(f2560,t2560,c2560.box),(f2576,t2576,c2576.box),(f2590,t2590,c2590.box),(f2595,t2595,c2595.box),(f2602,t2602,c2602.box),(f2610,t2610,c2610.box),(f2612,t2612,c2612.box),(f2619,t2619,c2619.box),(f2630,t2630,c2630.box),(f2634,t2634,c2634.box),(f2651,t2651,c2651.box),(f2652,t2652,c2652.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2545 : FifthStrict.CornerKernel.rawCheck f2545 t2545 c2545.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2545 : StrictCut c2545 := physical c2545 f2545 t2545 check2545
theorem check2547 : FifthStrict.CornerKernel.rawCheck f2547 t2547 c2547.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2547 : StrictCut c2547 := physical c2547 f2547 t2547 check2547
theorem check2548 : FifthStrict.CornerKernel.rawCheck f2548 t2548 c2548.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2548 : StrictCut c2548 := physical c2548 f2548 t2548 check2548
theorem check2549 : FifthStrict.CornerKernel.rawCheck f2549 t2549 c2549.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2549 : StrictCut c2549 := physical c2549 f2549 t2549 check2549
theorem check2555 : FifthStrict.CornerKernel.rawCheck f2555 t2555 c2555.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2555 : StrictCut c2555 := physical c2555 f2555 t2555 check2555
theorem check2556 : FifthStrict.CornerKernel.rawCheck f2556 t2556 c2556.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2556 : StrictCut c2556 := physical c2556 f2556 t2556 check2556
theorem check2560 : FifthStrict.CornerKernel.rawCheck f2560 t2560 c2560.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2560 : StrictCut c2560 := physical c2560 f2560 t2560 check2560
theorem check2576 : FifthStrict.CornerKernel.rawCheck f2576 t2576 c2576.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2576 : StrictCut c2576 := physical c2576 f2576 t2576 check2576
theorem check2590 : FifthStrict.CornerKernel.rawCheck f2590 t2590 c2590.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2590 : StrictCut c2590 := physical c2590 f2590 t2590 check2590
theorem check2595 : FifthStrict.CornerKernel.rawCheck f2595 t2595 c2595.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2595 : StrictCut c2595 := physical c2595 f2595 t2595 check2595
theorem check2602 : FifthStrict.CornerKernel.rawCheck f2602 t2602 c2602.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2602 : StrictCut c2602 := physical c2602 f2602 t2602 check2602
theorem check2610 : FifthStrict.CornerKernel.rawCheck f2610 t2610 c2610.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2610 : StrictCut c2610 := physical c2610 f2610 t2610 check2610
theorem check2612 : FifthStrict.CornerKernel.rawCheck f2612 t2612 c2612.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2612 : StrictCut c2612 := physical c2612 f2612 t2612 check2612
theorem check2619 : FifthStrict.CornerKernel.rawCheck f2619 t2619 c2619.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2619 : StrictCut c2619 := physical c2619 f2619 t2619 check2619
theorem check2630 : FifthStrict.CornerKernel.rawCheck f2630 t2630 c2630.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2630 : StrictCut c2630 := physical c2630 f2630 t2630 check2630
theorem check2634 : FifthStrict.CornerKernel.rawCheck f2634 t2634 c2634.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2634 : StrictCut c2634 := physical c2634 f2634 t2634 check2634
theorem check2651 : FifthStrict.CornerKernel.rawCheck f2651 t2651 c2651.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2651 : StrictCut c2651 := physical c2651 f2651 t2651 check2651
theorem check2652 : FifthStrict.CornerKernel.rawCheck f2652 t2652 c2652.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2652 : StrictCut c2652 := physical c2652 f2652 t2652 check2652
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2545
  · exact area2547
  · exact area2548
  · exact area2549
  · exact area2555
  · exact area2556
  · exact area2560
  · exact area2576
  · exact area2590
  · exact area2595
  · exact area2602
  · exact area2610
  · exact area2612
  · exact area2619
  · exact area2630
  · exact area2634
  · exact area2651
  · exact area2652
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0195
