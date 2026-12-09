import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0919
def c10394 : Cut := ⟨10394,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7905393966192771,-7534522176590841),(-11898673470999344,-11558711371827934),(-9579785470212997,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-612674737339064)]⟩
def f10394 : AnnotatedLeaf := [⟨⟨35332507442136825,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨960414453987751,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35764672141803358,[12, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t10394 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) (.branch (1,0) .done .done) .done) .done) .done)) .done)
def c10760 : Cut := ⟨10760,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10760 : AnnotatedLeaf := [⟨⟨6778913419257388,[5, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨36402755755894483,[5, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28875924862776063,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t10760 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) (.branch (1,3) .done .done)))
def c10763 : Cut := ⟨10763,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10763 : AnnotatedLeaf := [⟨⟨17265485614751427,[5, 9, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17977388414170023,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨36814720009006485,[4, 12, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t10763 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done .done)))) .done) .done)
def c10793 : Cut := ⟨10793,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10793 : AnnotatedLeaf := [⟨⟨15005806248366023,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27659415485792101,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29392372303769811,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10793 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done) .done)
def c11667 : Cut := ⟨11667,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11667 : AnnotatedLeaf := [⟨⟨18886024263500571,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2086803850153479,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51084765924273885,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t11667 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done)))) .done)
def c11671 : Cut := ⟨11671,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11671 : AnnotatedLeaf := [⟨⟨18886024263500571,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2086803850153479,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨51084765924273885,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t11671 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)) .done)
def c12081 : Cut := ⟨12081,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12081 : AnnotatedLeaf := [⟨⟨32300185822670641,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33931649087100365,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5825759128156928,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t12081 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))))
def c12246 : Cut := ⟨12246,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12246 : AnnotatedLeaf := [⟨⟨23482177239840743,[2, 7, 1, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨22415410749026998,[2, 7, 1, 3, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨26160006049060194,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,.terminal⟩]
def t12246 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done)))) .done)
def cuts : List Cut := [c10394,c10760,c10763,c10793,c11667,c11671,c12081,c12246]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10394,t10394,c10394.box),(f10760,t10760,c10760.box),(f10763,t10763,c10763.box),(f10793,t10793,c10793.box),(f11667,t11667,c11667.box),(f11671,t11671,c11671.box),(f12081,t12081,c12081.box),(f12246,t12246,c12246.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10394 : FifthStrict.CornerKernel.rawCheck f10394 t10394 c10394.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10394 : StrictCut c10394 := physical c10394 f10394 t10394 check10394
theorem check10760 : FifthStrict.CornerKernel.rawCheck f10760 t10760 c10760.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10760 : StrictCut c10760 := physical c10760 f10760 t10760 check10760
theorem check10763 : FifthStrict.CornerKernel.rawCheck f10763 t10763 c10763.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10763 : StrictCut c10763 := physical c10763 f10763 t10763 check10763
theorem check10793 : FifthStrict.CornerKernel.rawCheck f10793 t10793 c10793.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10793 : StrictCut c10793 := physical c10793 f10793 t10793 check10793
theorem check11667 : FifthStrict.CornerKernel.rawCheck f11667 t11667 c11667.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11667 : StrictCut c11667 := physical c11667 f11667 t11667 check11667
theorem check11671 : FifthStrict.CornerKernel.rawCheck f11671 t11671 c11671.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11671 : StrictCut c11671 := physical c11671 f11671 t11671 check11671
theorem check12081 : FifthStrict.CornerKernel.rawCheck f12081 t12081 c12081.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12081 : StrictCut c12081 := physical c12081 f12081 t12081 check12081
theorem check12246 : FifthStrict.CornerKernel.rawCheck f12246 t12246 c12246.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12246 : StrictCut c12246 := physical c12246 f12246 t12246 check12246
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10394
  · exact area10760
  · exact area10763
  · exact area10793
  · exact area11667
  · exact area11671
  · exact area12081
  · exact area12246
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0919
