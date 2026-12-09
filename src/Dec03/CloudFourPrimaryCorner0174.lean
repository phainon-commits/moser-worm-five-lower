import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0174
def c579 : Cut := ⟨579,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12504222748115971),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f579 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 4 8 true (.side 11 true) .terminal (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩]
def t579 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)) .done)
def c582 : Cut := ⟨582,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(5305678314021330,7074237752028440),(-2719696793371279,0),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f582 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t582 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done)))) .done)
def c649 : Cut := ⟨649,[(11790396253380733,14148475504056880),(137947636164554584,139716195602561694),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3767261088295419,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]⟩
def f649 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t649 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done) .done))
def c666 : Cut := ⟨666,[(4716158501352293,5895198126690366),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-4759469388399738,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f666 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t666 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))) .done)
def c784 : Cut := ⟨784,[(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(19037877553598947,21757574346970226),(10763603109415485,11301783264886259),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f784 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t784 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done))
def c786 : Cut := ⟨786,[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11080294794060298),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]⟩
def f786 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t786 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done))
def c790 : Cut := ⟨790,[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8498531728060332),(10878787173485113,12238635570170752),(8626882876288510,9687242798473936),(0,1359848396685639),(1035875472307279,2152720621883097)]⟩
def f790 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩]
def t790 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)) .done)
def c827 : Cut := ⟨827,[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12377719877174866),(-21757574346970227,-16318180760227671),(12916323731298582,17176898314137061),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]⟩
def f827 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 0, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t827 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)) .done)
def cuts : List Cut := [c579,c582,c649,c666,c784,c786,c790,c827]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f579,t579,c579.box),(f582,t582,c582.box),(f649,t649,c649.box),(f666,t666,c666.box),(f784,t784,c784.box),(f786,t786,c786.box),(f790,t790,c790.box),(f827,t827,c827.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check579 : FifthStrict.CornerKernel.rawCheck f579 t579 c579.box = true := check_of_batch batchCheckOK 0 rfl
theorem area579 : StrictCut c579 := physical c579 f579 t579 check579
theorem check582 : FifthStrict.CornerKernel.rawCheck f582 t582 c582.box = true := check_of_batch batchCheckOK 1 rfl
theorem area582 : StrictCut c582 := physical c582 f582 t582 check582
theorem check649 : FifthStrict.CornerKernel.rawCheck f649 t649 c649.box = true := check_of_batch batchCheckOK 2 rfl
theorem area649 : StrictCut c649 := physical c649 f649 t649 check649
theorem check666 : FifthStrict.CornerKernel.rawCheck f666 t666 c666.box = true := check_of_batch batchCheckOK 3 rfl
theorem area666 : StrictCut c666 := physical c666 f666 t666 check666
theorem check784 : FifthStrict.CornerKernel.rawCheck f784 t784 c784.box = true := check_of_batch batchCheckOK 4 rfl
theorem area784 : StrictCut c784 := physical c784 f784 t784 check784
theorem check786 : FifthStrict.CornerKernel.rawCheck f786 t786 c786.box = true := check_of_batch batchCheckOK 5 rfl
theorem area786 : StrictCut c786 := physical c786 f786 t786 check786
theorem check790 : FifthStrict.CornerKernel.rawCheck f790 t790 c790.box = true := check_of_batch batchCheckOK 6 rfl
theorem area790 : StrictCut c790 := physical c790 f790 t790 check790
theorem check827 : FifthStrict.CornerKernel.rawCheck f827 t827 c827.box = true := check_of_batch batchCheckOK 7 rfl
theorem area827 : StrictCut c827 := physical c827 f827 t827 check827
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area579
  · exact area582
  · exact area649
  · exact area666
  · exact area784
  · exact area786
  · exact area790
  · exact area827
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0174
