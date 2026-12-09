import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0076
def c636 : Cut := ⟨636,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,11867024649797978),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f636 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t636 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
def c638 : Cut := ⟨638,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-679924198342820,0),(6458161865649291,8610882487532388),(0,679924198342819),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f638 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t638 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c642 : Cut := ⟨642,[(4716158501352293,5305678314021329),(124683440379501259,125567720098504814),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f642 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t642 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) .done .done)))
def c651 : Cut := ⟨651,[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,7074237752028440),(0,3102606884921156),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(561620490811312,4305441243766194)]⟩
def f651 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t651 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))
def c653 : Cut := ⟨653,[(14148475504056880,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(9178976677628063,9518938776799473),(4170896204898500,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def f653 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t653 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)
def c654 : Cut := ⟨654,[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(2152720621883097,2690900777353871),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f654 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t654 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c661 : Cut := ⟨661,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]⟩
def f661 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t661 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c664 : Cut := ⟨664,[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4759469388399738,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f664 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t664 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)
def cuts : List Cut := [c636,c638,c642,c651,c653,c654,c661,c664]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f636,t636,c636.box),(f638,t638,c638.box),(f642,t642,c642.box),(f651,t651,c651.box),(f653,t653,c653.box),(f654,t654,c654.box),(f661,t661,c661.box),(f664,t664,c664.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check636 : FifthStrict.CornerKernel.rawCheck f636 t636 c636.box = true := check_of_batch batchCheckOK 0 rfl
theorem area636 : StrictCut c636 := physical c636 f636 t636 check636
theorem check638 : FifthStrict.CornerKernel.rawCheck f638 t638 c638.box = true := check_of_batch batchCheckOK 1 rfl
theorem area638 : StrictCut c638 := physical c638 f638 t638 check638
theorem check642 : FifthStrict.CornerKernel.rawCheck f642 t642 c642.box = true := check_of_batch batchCheckOK 2 rfl
theorem area642 : StrictCut c642 := physical c642 f642 t642 check642
theorem check651 : FifthStrict.CornerKernel.rawCheck f651 t651 c651.box = true := check_of_batch batchCheckOK 3 rfl
theorem area651 : StrictCut c651 := physical c651 f651 t651 check651
theorem check653 : FifthStrict.CornerKernel.rawCheck f653 t653 c653.box = true := check_of_batch batchCheckOK 4 rfl
theorem area653 : StrictCut c653 := physical c653 f653 t653 check653
theorem check654 : FifthStrict.CornerKernel.rawCheck f654 t654 c654.box = true := check_of_batch batchCheckOK 5 rfl
theorem area654 : StrictCut c654 := physical c654 f654 t654 check654
theorem check661 : FifthStrict.CornerKernel.rawCheck f661 t661 c661.box = true := check_of_batch batchCheckOK 6 rfl
theorem area661 : StrictCut c661 := physical c661 f661 t661 check661
theorem check664 : FifthStrict.CornerKernel.rawCheck f664 t664 c664.box = true := check_of_batch batchCheckOK 7 rfl
theorem area664 : StrictCut c664 := physical c664 f664 t664 check664
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area636
  · exact area638
  · exact area642
  · exact area651
  · exact area653
  · exact area654
  · exact area661
  · exact area664
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0076
