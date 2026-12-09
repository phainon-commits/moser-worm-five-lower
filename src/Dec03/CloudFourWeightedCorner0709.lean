import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0709
def c19604 : Cut := ⟨19604,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-102638836947624)]⟩
def f19604 : AnnotatedLeaf := [⟨⟨12571772779358856,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9222626817217235,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22198942530777659,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28064251910574185,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19604 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (2,0) .done .done)) .done))
def c19628 : Cut := ⟨19628,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f19628 : AnnotatedLeaf := [⟨⟨2828121713833082,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17539721504197458,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8093344318831033,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43596406501066361,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t19628 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))
def c19631 : Cut := ⟨19631,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f19631 : AnnotatedLeaf := [⟨⟨13691492824455498,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12833823491508907,[6, 2, 7, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨15347495808593999,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30184781913369530,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19631 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c19665 : Cut := ⟨19665,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f19665 : AnnotatedLeaf := [⟨⟨30864873489332916,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11869864943982170,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨4637247008760462,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24685608595852386,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t19665 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))
def c19695 : Cut := ⟨19695,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,7074237752028440),(-4759469388399738,-4079545190056918),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f19695 : AnnotatedLeaf := [⟨⟨19285520173586584,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11193485013309411,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12876585324404366,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨28702003526627573,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t19695 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))))
def c19696 : Cut := ⟨19696,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-48987634730744)]⟩
def f19696 : AnnotatedLeaf := [⟨⟨12861234462816253,[0, 6, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨26644885535864197,[12, 0, 6, 2, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20884220866021194,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨11667253173226289,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩]
def t19696 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done)))
def c19744 : Cut := ⟨19744,[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19744 : AnnotatedLeaf := [⟨⟨3577388611006928,[9, 2, 6, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨34791074353431877,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13023611376949175,[9, 2, 6, 10, 1, 7, 8, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨20665519696539954,[9, 6, 1, 11, 4, 12]⟩,.terminal⟩]
def t19744 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done)
def c19841 : Cut := ⟨19841,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19841 : AnnotatedLeaf := [⟨⟨217117601286809,[0, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11420588006883511,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21250555425983560,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39169333003774055,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19841 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
def cuts : List Cut := [c19604,c19628,c19631,c19665,c19695,c19696,c19744,c19841]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19604,t19604,c19604.box),(f19628,t19628,c19628.box),(f19631,t19631,c19631.box),(f19665,t19665,c19665.box),(f19695,t19695,c19695.box),(f19696,t19696,c19696.box),(f19744,t19744,c19744.box),(f19841,t19841,c19841.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19604 : FifthStrict.CornerKernel.rawCheck f19604 t19604 c19604.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19604 : StrictCut c19604 := physical c19604 f19604 t19604 check19604
theorem check19628 : FifthStrict.CornerKernel.rawCheck f19628 t19628 c19628.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19628 : StrictCut c19628 := physical c19628 f19628 t19628 check19628
theorem check19631 : FifthStrict.CornerKernel.rawCheck f19631 t19631 c19631.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19631 : StrictCut c19631 := physical c19631 f19631 t19631 check19631
theorem check19665 : FifthStrict.CornerKernel.rawCheck f19665 t19665 c19665.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19665 : StrictCut c19665 := physical c19665 f19665 t19665 check19665
theorem check19695 : FifthStrict.CornerKernel.rawCheck f19695 t19695 c19695.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19695 : StrictCut c19695 := physical c19695 f19695 t19695 check19695
theorem check19696 : FifthStrict.CornerKernel.rawCheck f19696 t19696 c19696.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19696 : StrictCut c19696 := physical c19696 f19696 t19696 check19696
theorem check19744 : FifthStrict.CornerKernel.rawCheck f19744 t19744 c19744.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19744 : StrictCut c19744 := physical c19744 f19744 t19744 check19744
theorem check19841 : FifthStrict.CornerKernel.rawCheck f19841 t19841 c19841.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19841 : StrictCut c19841 := physical c19841 f19841 t19841 check19841
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19604
  · exact area19628
  · exact area19631
  · exact area19665
  · exact area19695
  · exact area19696
  · exact area19744
  · exact area19841
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0709
