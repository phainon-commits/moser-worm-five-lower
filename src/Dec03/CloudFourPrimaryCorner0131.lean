import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0131
def c581 : Cut := ⟨581,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,2690900777353871)]⟩
def f581 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t581 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))) .done)
def c583 : Cut := ⟨583,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,7752762291077572),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-12238635570170754,-10878787173485114),(0,4305441243766194)]⟩
def f583 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def t583 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done)
def c586 : Cut := ⟨586,[(7074237752028440,8253277377366513),(125567720098504814,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(653178310947784,4305441243766194)]⟩
def f586 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t586 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (2,0) .done .done) .done)))
def c602 : Cut := ⟨602,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(3014824882712270,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16599977834383676),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f602 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t602 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)
def c604 : Cut := ⟨604,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,13218105258585067),(-5439393586742557,0),(2930984430897260,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f604 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t604 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))
def c622 : Cut := ⟨622,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5380082981089939),(0,3329229459322320)]⟩
def f622 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t622 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)
def c635 : Cut := ⟨635,[(4716158501352293,5895198126690366),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,12916323731298582),(0,2719696793371278),(683972844335833,4305441243766194)]⟩
def f635 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t635 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (2,0) .done .done) .done)))
def c639 : Cut := ⟨639,[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12085643787229350),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f639 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t639 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def cuts : List Cut := [c581,c583,c586,c602,c604,c622,c635,c639]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f581,t581,c581.box),(f583,t583,c583.box),(f586,t586,c586.box),(f602,t602,c602.box),(f604,t604,c604.box),(f622,t622,c622.box),(f635,t635,c635.box),(f639,t639,c639.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check581 : FifthStrict.CornerKernel.rawCheck f581 t581 c581.box = true := check_of_batch batchCheckOK 0 rfl
theorem area581 : StrictCut c581 := physical c581 f581 t581 check581
theorem check583 : FifthStrict.CornerKernel.rawCheck f583 t583 c583.box = true := check_of_batch batchCheckOK 1 rfl
theorem area583 : StrictCut c583 := physical c583 f583 t583 check583
theorem check586 : FifthStrict.CornerKernel.rawCheck f586 t586 c586.box = true := check_of_batch batchCheckOK 2 rfl
theorem area586 : StrictCut c586 := physical c586 f586 t586 check586
theorem check602 : FifthStrict.CornerKernel.rawCheck f602 t602 c602.box = true := check_of_batch batchCheckOK 3 rfl
theorem area602 : StrictCut c602 := physical c602 f602 t602 check602
theorem check604 : FifthStrict.CornerKernel.rawCheck f604 t604 c604.box = true := check_of_batch batchCheckOK 4 rfl
theorem area604 : StrictCut c604 := physical c604 f604 t604 check604
theorem check622 : FifthStrict.CornerKernel.rawCheck f622 t622 c622.box = true := check_of_batch batchCheckOK 5 rfl
theorem area622 : StrictCut c622 := physical c622 f622 t622 check622
theorem check635 : FifthStrict.CornerKernel.rawCheck f635 t635 c635.box = true := check_of_batch batchCheckOK 6 rfl
theorem area635 : StrictCut c635 := physical c635 f635 t635 check635
theorem check639 : FifthStrict.CornerKernel.rawCheck f639 t639 c639.box = true := check_of_batch batchCheckOK 7 rfl
theorem area639 : StrictCut c639 := physical c639 f639 t639 check639
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area581
  · exact area583
  · exact area586
  · exact area602
  · exact area604
  · exact area622
  · exact area635
  · exact area639
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0131
