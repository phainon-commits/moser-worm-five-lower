import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0297
def c32402 : Cut := ⟨32402,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-1359848396685640,0),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32402 : AnnotatedLeaf := [⟨⟨21767395869095190,[0, 9, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26523831110368373,[7, 12, 0, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23766367058464372,[7, 12, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t32402 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c32405 : Cut := ⟨32405,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32405 : AnnotatedLeaf := [⟨⟨14904529170735057,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨44939162297357005,[9, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12213902569835873,[9, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t32405 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c32416 : Cut := ⟨32416,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-8159090380113836,-2719696793371279),(4305441243766194,8530319215094224),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32416 : AnnotatedLeaf := [⟨⟨27660171874356717,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2948100127093901,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41449322036477317,[0, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t32416 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c32473 : Cut := ⟨32473,[(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
def f32473 : AnnotatedLeaf := [⟨⟨18591349109309677,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14164402765209660,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39301842163408598,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32473 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c32587 : Cut := ⟨32587,[(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32587 : AnnotatedLeaf := [⟨⟨1222019621200043,[0, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31220724585227264,[0, 8, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39614849831500627,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t32587 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done .done))
def c32636 : Cut := ⟨32636,[(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32636 : AnnotatedLeaf := [⟨⟨34758402829043254,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19459916503978488,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17839274704906192,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32636 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done .done) .done)
def c32643 : Cut := ⟨32643,[(0,4716158501352293),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f32643 : AnnotatedLeaf := [⟨⟨43154735891095081,[4, 12, 0, 8, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨21867998596476083,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7034859550356771,[0, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32643 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c32812 : Cut := ⟨32812,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f32812 : AnnotatedLeaf := [⟨⟨20488142702390671,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28300027456742828,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23269423878794435,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32812 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c32402,c32405,c32416,c32473,c32587,c32636,c32643,c32812]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32402,t32402,c32402.box),(f32405,t32405,c32405.box),(f32416,t32416,c32416.box),(f32473,t32473,c32473.box),(f32587,t32587,c32587.box),(f32636,t32636,c32636.box),(f32643,t32643,c32643.box),(f32812,t32812,c32812.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32402 : FifthStrict.CornerKernel.rawCheck f32402 t32402 c32402.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32402 : StrictCut c32402 := physical c32402 f32402 t32402 check32402
theorem check32405 : FifthStrict.CornerKernel.rawCheck f32405 t32405 c32405.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32405 : StrictCut c32405 := physical c32405 f32405 t32405 check32405
theorem check32416 : FifthStrict.CornerKernel.rawCheck f32416 t32416 c32416.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32416 : StrictCut c32416 := physical c32416 f32416 t32416 check32416
theorem check32473 : FifthStrict.CornerKernel.rawCheck f32473 t32473 c32473.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32473 : StrictCut c32473 := physical c32473 f32473 t32473 check32473
theorem check32587 : FifthStrict.CornerKernel.rawCheck f32587 t32587 c32587.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32587 : StrictCut c32587 := physical c32587 f32587 t32587 check32587
theorem check32636 : FifthStrict.CornerKernel.rawCheck f32636 t32636 c32636.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32636 : StrictCut c32636 := physical c32636 f32636 t32636 check32636
theorem check32643 : FifthStrict.CornerKernel.rawCheck f32643 t32643 c32643.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32643 : StrictCut c32643 := physical c32643 f32643 t32643 check32643
theorem check32812 : FifthStrict.CornerKernel.rawCheck f32812 t32812 c32812.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32812 : StrictCut c32812 := physical c32812 f32812 t32812 check32812
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32402
  · exact area32405
  · exact area32416
  · exact area32473
  · exact area32587
  · exact area32636
  · exact area32643
  · exact area32812
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0297
