import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0160
def c4108 : Cut := ⟨4108,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4108 : AnnotatedLeaf := [⟨⟨45005804932472832,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14739459239259648,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1582791864662784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨10729538001532672,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4108 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c4150 : Cut := ⟨4150,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4150 : AnnotatedLeaf := [⟨⟨26895360616396288,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨16933614659744512,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15315312239107328,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨12913306522679808,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4150 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,1) .done .done))) .done)
def c5571 : Cut := ⟨5571,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5571 : AnnotatedLeaf := [⟨⟨22524131154508800,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨21244624683521792,[6, 2, 10, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨15827037713990912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨12461800485906432,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t5571 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done)))
def c5708 : Cut := ⟨5708,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5708 : AnnotatedLeaf := [⟨⟨36072200439157248,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨24054503984806912,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨3771782947240704,[1, 8, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨8159106666723072,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩]
def t5708 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done .done)) .done) .done)
def c6128 : Cut := ⟨6128,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f6128 : AnnotatedLeaf := [⟨⟨17283716513209600,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨26373000246174720,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨22719319482662400,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨5681557795881216,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t6128 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))
def c6545 : Cut := ⟨6545,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f6545 : AnnotatedLeaf := [⟨⟨5210762999215872,[4, 7, 0, 2, 8, 10, 1]⟩,.terminal⟩,⟨⟨37611610613822720,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨16903536301407488,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12331684123481856,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩]
def t6545 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done .done))))
def c6783 : Cut := ⟨6783,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f6783 : AnnotatedLeaf := [⟨⟨42322118377708800,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14872972703619328,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨8673989140291072,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨6188513816308736,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t6783 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) .done .done))))
def c7383 : Cut := ⟨7383,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f7383 : AnnotatedLeaf := [⟨⟨1453163930332160,[9, 6, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨46966690868472576,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13954432386839808,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨9683306852283392,[9, 6, 2, 1, 4, 0]⟩,.terminal⟩]
def t7383 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done)))
def cuts : List Cut := [c4108,c4150,c5571,c5708,c6128,c6545,c6783,c7383]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4108,t4108,c4108.box),(f4150,t4150,c4150.box),(f5571,t5571,c5571.box),(f5708,t5708,c5708.box),(f6128,t6128,c6128.box),(f6545,t6545,c6545.box),(f6783,t6783,c6783.box),(f7383,t7383,c7383.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4108 : FifthStrict.CornerKernel.rawCheck f4108 t4108 c4108.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4108 : StrictCut c4108 := physical c4108 f4108 t4108 check4108
theorem check4150 : FifthStrict.CornerKernel.rawCheck f4150 t4150 c4150.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4150 : StrictCut c4150 := physical c4150 f4150 t4150 check4150
theorem check5571 : FifthStrict.CornerKernel.rawCheck f5571 t5571 c5571.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5571 : StrictCut c5571 := physical c5571 f5571 t5571 check5571
theorem check5708 : FifthStrict.CornerKernel.rawCheck f5708 t5708 c5708.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5708 : StrictCut c5708 := physical c5708 f5708 t5708 check5708
theorem check6128 : FifthStrict.CornerKernel.rawCheck f6128 t6128 c6128.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6128 : StrictCut c6128 := physical c6128 f6128 t6128 check6128
theorem check6545 : FifthStrict.CornerKernel.rawCheck f6545 t6545 c6545.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6545 : StrictCut c6545 := physical c6545 f6545 t6545 check6545
theorem check6783 : FifthStrict.CornerKernel.rawCheck f6783 t6783 c6783.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6783 : StrictCut c6783 := physical c6783 f6783 t6783 check6783
theorem check7383 : FifthStrict.CornerKernel.rawCheck f7383 t7383 c7383.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7383 : StrictCut c7383 := physical c7383 f7383 t7383 check7383
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4108
  · exact area4150
  · exact area5571
  · exact area5708
  · exact area6128
  · exact area6545
  · exact area6783
  · exact area7383
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0160
