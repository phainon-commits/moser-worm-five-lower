import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0200
def c529 : Cut := ⟨529,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(1368597809897709,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,7914358651467029),(-8159090380113836,-5439393586742557),(-3883865407543536,0)]⟩
def f529 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t529 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)) .done) .done)
def c552 : Cut := ⟨552,[(0,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(7265432098855452,7534522176590839),(-5439393586742557,-4079545190056918),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f552 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t552 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)) .done) .done)
def c600 : Cut := ⟨600,[(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8918438710405072,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]⟩
def f600 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩]
def t600 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done)) .done)
def c601 : Cut := ⟨601,[(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(12379916066049770,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(435677507375881,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f601 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t601 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done))))
def c612 : Cut := ⟨612,[(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(6788298056189700,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f612 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t612 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done)))
def c650 : Cut := ⟨650,[(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(2959990855089258,3229080932824645),(-1359848396685640,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f650 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t650 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))))
def c655 : Cut := ⟨655,[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2152720621883097,2690900777353871),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3537568860388241)]⟩
def f655 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t655 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)))
def c663 : Cut := ⟨663,[(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f663 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t663 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done))) .done))
def cuts : List Cut := [c529,c552,c600,c601,c612,c650,c655,c663]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f529,t529,c529.box),(f552,t552,c552.box),(f600,t600,c600.box),(f601,t601,c601.box),(f612,t612,c612.box),(f650,t650,c650.box),(f655,t655,c655.box),(f663,t663,c663.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check529 : FifthStrict.CornerKernel.rawCheck f529 t529 c529.box = true := check_of_batch batchCheckOK 0 rfl
theorem area529 : StrictCut c529 := physical c529 f529 t529 check529
theorem check552 : FifthStrict.CornerKernel.rawCheck f552 t552 c552.box = true := check_of_batch batchCheckOK 1 rfl
theorem area552 : StrictCut c552 := physical c552 f552 t552 check552
theorem check600 : FifthStrict.CornerKernel.rawCheck f600 t600 c600.box = true := check_of_batch batchCheckOK 2 rfl
theorem area600 : StrictCut c600 := physical c600 f600 t600 check600
theorem check601 : FifthStrict.CornerKernel.rawCheck f601 t601 c601.box = true := check_of_batch batchCheckOK 3 rfl
theorem area601 : StrictCut c601 := physical c601 f601 t601 check601
theorem check612 : FifthStrict.CornerKernel.rawCheck f612 t612 c612.box = true := check_of_batch batchCheckOK 4 rfl
theorem area612 : StrictCut c612 := physical c612 f612 t612 check612
theorem check650 : FifthStrict.CornerKernel.rawCheck f650 t650 c650.box = true := check_of_batch batchCheckOK 5 rfl
theorem area650 : StrictCut c650 := physical c650 f650 t650 check650
theorem check655 : FifthStrict.CornerKernel.rawCheck f655 t655 c655.box = true := check_of_batch batchCheckOK 6 rfl
theorem area655 : StrictCut c655 := physical c655 f655 t655 check655
theorem check663 : FifthStrict.CornerKernel.rawCheck f663 t663 c663.box = true := check_of_batch batchCheckOK 7 rfl
theorem area663 : StrictCut c663 := physical c663 f663 t663 check663
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area529
  · exact area552
  · exact area600
  · exact area601
  · exact area612
  · exact area650
  · exact area655
  · exact area663
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0200
