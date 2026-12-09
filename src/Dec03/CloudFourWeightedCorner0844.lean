import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0844
def c21644 : Cut := ⟨21644,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21644 : AnnotatedLeaf := [⟨⟨16394884211978483,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18340634312855348,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨10825735501276364,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26496340011817739,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21644 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done) .done))
def c21839 : Cut := ⟨21839,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21839 : AnnotatedLeaf := [⟨⟨15722097572146213,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8464147213279719,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27525648344680843,[2, 7, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20345700907821158,[6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t21839 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,1) .done .done)))))
def c21850 : Cut := ⟨21850,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9687242798473938,-9149062643003164),(-13450434794434036,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-394990186902365)]⟩
def f21850 : AnnotatedLeaf := [⟨⟨12002422298144702,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2356673442497691,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9493275779448763,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨48205222517836778,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t21850 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,0) (.branch (1,1) (.branch (2,0) .done .done) .done) .done)))
def c25804 : Cut := ⟨25804,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f25804 : AnnotatedLeaf := [⟨⟨1803874388820363,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1530398309451076,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨22620495308570225,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46102826031086270,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25804 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done))
def c25960 : Cut := ⟨25960,[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f25960 : AnnotatedLeaf := [⟨⟨24269895293423059,[4, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15008366742912567,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22121279864729897,[8, 9, 0, 2, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10658052136862412,[8, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t25960 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done) .done)
def c25971 : Cut := ⟨25971,[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f25971 : AnnotatedLeaf := [⟨⟨10659258669216983,[2, 1, 11, 7, 8, 9]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28209235897061356,[8, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9317679718894923,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23871419752754673,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t25971 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)) .done)
def c25976 : Cut := ⟨25976,[(61310060517579817,66026219018932111),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-17098840484243595,-12916323731298583),(-8159090380113836,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f25976 : AnnotatedLeaf := [⟨⟨794607408885295,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23930896258919663,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11322799882316537,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨36009290487806439,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t25976 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (2,1) .done (.branch (2,3) .done .done)) (.branch (1,0) .done .done)))
def c25995 : Cut := ⟨25995,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,0),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f25995 : AnnotatedLeaf := [⟨⟨1192044526771393,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20044470116725906,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32714427492856932,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18106651901573704,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25995 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))
def cuts : List Cut := [c21644,c21839,c21850,c25804,c25960,c25971,c25976,c25995]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21644,t21644,c21644.box),(f21839,t21839,c21839.box),(f21850,t21850,c21850.box),(f25804,t25804,c25804.box),(f25960,t25960,c25960.box),(f25971,t25971,c25971.box),(f25976,t25976,c25976.box),(f25995,t25995,c25995.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21644 : FifthStrict.CornerKernel.rawCheck f21644 t21644 c21644.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21644 : StrictCut c21644 := physical c21644 f21644 t21644 check21644
theorem check21839 : FifthStrict.CornerKernel.rawCheck f21839 t21839 c21839.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21839 : StrictCut c21839 := physical c21839 f21839 t21839 check21839
theorem check21850 : FifthStrict.CornerKernel.rawCheck f21850 t21850 c21850.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21850 : StrictCut c21850 := physical c21850 f21850 t21850 check21850
theorem check25804 : FifthStrict.CornerKernel.rawCheck f25804 t25804 c25804.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25804 : StrictCut c25804 := physical c25804 f25804 t25804 check25804
theorem check25960 : FifthStrict.CornerKernel.rawCheck f25960 t25960 c25960.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25960 : StrictCut c25960 := physical c25960 f25960 t25960 check25960
theorem check25971 : FifthStrict.CornerKernel.rawCheck f25971 t25971 c25971.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25971 : StrictCut c25971 := physical c25971 f25971 t25971 check25971
theorem check25976 : FifthStrict.CornerKernel.rawCheck f25976 t25976 c25976.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25976 : StrictCut c25976 := physical c25976 f25976 t25976 check25976
theorem check25995 : FifthStrict.CornerKernel.rawCheck f25995 t25995 c25995.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25995 : StrictCut c25995 := physical c25995 f25995 t25995 check25995
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21644
  · exact area21839
  · exact area21850
  · exact area25804
  · exact area25960
  · exact area25971
  · exact area25976
  · exact area25995
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0844
