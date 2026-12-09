import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0510
def c2430 : Cut := ⟨2430,[(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,14342408369143811),(-16318180760227671,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f2430 : AnnotatedLeaf := [⟨⟨726167249388652,[9, 0, 5, 1, 4, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28767986550074919,[4, 12, 9, 10, 1]⟩,.terminal⟩,⟨⟨22983626239075038,[4, 12, 9, 2, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨19579813999389325,[9, 0, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t2430 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)
def c2454 : Cut := ⟨2454,[(66026219018932111,70742377520284405),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,16318180760227669),(-12916323731298583,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]⟩
def f2454 : AnnotatedLeaf := [⟨⟨1003071036448730,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20989690866722790,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨17522756823178199,[0, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32542075311578215,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t2454 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c2474 : Cut := ⟨2474,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,14148475504056880),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f2474 : AnnotatedLeaf := [⟨⟨10027616571687284,[4, 7, 0, 2, 8, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38179870404247358,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3313416996771448,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20536690065221844,[7, 0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2474 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c2514 : Cut := ⟨2514,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(-679924198342820,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2514 : AnnotatedLeaf := [⟨⟨22579128340869744,[0, 8, 2, 5, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨21523617750647882,[7, 0, 2, 1, 4]⟩,.terminal⟩,⟨⟨13400552420558121,[7, 0, 8, 1, 4]⟩,.terminal⟩,⟨⟨14554295525852188,[0, 8, 2, 3, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t2514 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c2523 : Cut := ⟨2523,[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,21222713256085320),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2523 : AnnotatedLeaf := [⟨⟨12554512679743763,[4, 0, 8, 1, 3, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11089116012664827,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨23446315832612729,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨24967649512906616,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t2523 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)
def c2572 : Cut := ⟨2572,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f2572 : AnnotatedLeaf := [⟨⟨9138400569043746,[2, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11896693139163996,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31362856099796850,[2, 7, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19659644229923342,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2572 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done)
def c2641 : Cut := ⟨2641,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2641 : AnnotatedLeaf := [⟨⟨5355519051685566,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10398852540369482,[0, 6, 2, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29104252031621789,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27198970414251097,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2641 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))
def c2664 : Cut := ⟨2664,[(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2664 : AnnotatedLeaf := [⟨⟨21774003816924840,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨30308177240074791,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨9219673311333135,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨10755739669595168,[0, 2, 7, 1, 5]⟩,.terminal⟩]
def t2664 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c2430,c2454,c2474,c2514,c2523,c2572,c2641,c2664]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2430,t2430,c2430.box),(f2454,t2454,c2454.box),(f2474,t2474,c2474.box),(f2514,t2514,c2514.box),(f2523,t2523,c2523.box),(f2572,t2572,c2572.box),(f2641,t2641,c2641.box),(f2664,t2664,c2664.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2430 : FifthStrict.CornerKernel.rawCheck f2430 t2430 c2430.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2430 : StrictCut c2430 := physical c2430 f2430 t2430 check2430
theorem check2454 : FifthStrict.CornerKernel.rawCheck f2454 t2454 c2454.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2454 : StrictCut c2454 := physical c2454 f2454 t2454 check2454
theorem check2474 : FifthStrict.CornerKernel.rawCheck f2474 t2474 c2474.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2474 : StrictCut c2474 := physical c2474 f2474 t2474 check2474
theorem check2514 : FifthStrict.CornerKernel.rawCheck f2514 t2514 c2514.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2514 : StrictCut c2514 := physical c2514 f2514 t2514 check2514
theorem check2523 : FifthStrict.CornerKernel.rawCheck f2523 t2523 c2523.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2523 : StrictCut c2523 := physical c2523 f2523 t2523 check2523
theorem check2572 : FifthStrict.CornerKernel.rawCheck f2572 t2572 c2572.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2572 : StrictCut c2572 := physical c2572 f2572 t2572 check2572
theorem check2641 : FifthStrict.CornerKernel.rawCheck f2641 t2641 c2641.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2641 : StrictCut c2641 := physical c2641 f2641 t2641 check2641
theorem check2664 : FifthStrict.CornerKernel.rawCheck f2664 t2664 c2664.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2664 : StrictCut c2664 := physical c2664 f2664 t2664 check2664
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2430
  · exact area2454
  · exact area2474
  · exact area2514
  · exact area2523
  · exact area2572
  · exact area2641
  · exact area2664
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0510
