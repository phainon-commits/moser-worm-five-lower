import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0731
def c5256 : Cut := ⟨5256,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5256 : AnnotatedLeaf := [⟨⟨11079639502300117,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2429988155677878,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨33759505872844359,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3998504283856672,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20789956223248909,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5256 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done))))
def c6550 : Cut := ⟨6550,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6550 : AnnotatedLeaf := [⟨⟨42482779501676,[9, 5, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6758608447190020,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23831471863479702,[9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨30681357322270952,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10743673625485583,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6550 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))
def c6568 : Cut := ⟨6568,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14962091428079005),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6568 : AnnotatedLeaf := [⟨⟨9208215154294461,[9, 2, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13592726348919979,[4, 0, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16476559821100927,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨111372865863367,[4, 0, 9, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32668719847749199,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t6568 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done)
def c6587 : Cut := ⟨6587,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,11968034985120346),(-10878787173485114,-5439393586742557),(4464844891569077,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6587 : AnnotatedLeaf := [⟨⟨34724983707182578,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9058449921211642,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8845766528301828,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13601560740462656,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5826833140769230,[4, 0, 9, 2, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6587 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def c6605 : Cut := ⟨6605,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6605 : AnnotatedLeaf := [⟨⟨11469946161762799,[0, 9, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3494606465498164,[0, 6, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10744647062267115,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27993846813340328,[0, 6, 2, 10, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18354547535059527,[0, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t6605 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))
def c6656 : Cut := ⟨6656,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6656 : AnnotatedLeaf := [⟨⟨9901959224554620,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7838248178052437,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25046475837040497,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6295343696695326,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22975567101585054,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t6656 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)))
def c6659 : Cut := ⟨6659,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6659 : AnnotatedLeaf := [⟨⟨9901959224554620,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7838248178052437,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25046475837040497,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6295343696695326,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22975567101585054,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t6659 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)))
def c6661 : Cut := ⟨6661,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6661 : AnnotatedLeaf := [⟨⟨15007573878197794,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11036136808533808,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18261710386136795,[0, 9, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11111857882634497,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨16640315082425040,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6661 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)
def cuts : List Cut := [c5256,c6550,c6568,c6587,c6605,c6656,c6659,c6661]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5256,t5256,c5256.box),(f6550,t6550,c6550.box),(f6568,t6568,c6568.box),(f6587,t6587,c6587.box),(f6605,t6605,c6605.box),(f6656,t6656,c6656.box),(f6659,t6659,c6659.box),(f6661,t6661,c6661.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5256 : FifthStrict.CornerKernel.rawCheck f5256 t5256 c5256.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5256 : StrictCut c5256 := physical c5256 f5256 t5256 check5256
theorem check6550 : FifthStrict.CornerKernel.rawCheck f6550 t6550 c6550.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6550 : StrictCut c6550 := physical c6550 f6550 t6550 check6550
theorem check6568 : FifthStrict.CornerKernel.rawCheck f6568 t6568 c6568.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6568 : StrictCut c6568 := physical c6568 f6568 t6568 check6568
theorem check6587 : FifthStrict.CornerKernel.rawCheck f6587 t6587 c6587.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6587 : StrictCut c6587 := physical c6587 f6587 t6587 check6587
theorem check6605 : FifthStrict.CornerKernel.rawCheck f6605 t6605 c6605.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6605 : StrictCut c6605 := physical c6605 f6605 t6605 check6605
theorem check6656 : FifthStrict.CornerKernel.rawCheck f6656 t6656 c6656.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6656 : StrictCut c6656 := physical c6656 f6656 t6656 check6656
theorem check6659 : FifthStrict.CornerKernel.rawCheck f6659 t6659 c6659.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6659 : StrictCut c6659 := physical c6659 f6659 t6659 check6659
theorem check6661 : FifthStrict.CornerKernel.rawCheck f6661 t6661 c6661.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6661 : StrictCut c6661 := physical c6661 f6661 t6661 check6661
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5256
  · exact area6550
  · exact area6568
  · exact area6587
  · exact area6605
  · exact area6656
  · exact area6659
  · exact area6661
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0731
