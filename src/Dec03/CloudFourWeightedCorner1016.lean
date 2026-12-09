import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1016
def c10853 : Cut := ⟨10853,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f10853 : AnnotatedLeaf := [⟨⟨15469299628895908,[0, 11, 7, 8, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨37768633137675845,[0, 6, 2, 3, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18819661271356181,[0, 11, 7, 3, 5]⟩,.terminal⟩]
def t10853 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done) .done))) .done)
def c11656 : Cut := ⟨11656,[(9432317002704587,14148475504056880),(431528502873734856,452751216129820178),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11656 : AnnotatedLeaf := [⟨⟨24140254746607166,[8, 9, 2, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7179475819906707,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨40737863471414062,[4, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t11656 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,1) (.branch (1,2) (.branch (0,1) .done .done) .done) .done) .done))) (.branch (1,1) .done .done))
def c15935 : Cut := ⟨15935,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15935 : AnnotatedLeaf := [⟨⟨37100472145141170,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨14373464039252652,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20583657853534112,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15935 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done))) .done) .done)
def c16277 : Cut := ⟨16277,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16277 : AnnotatedLeaf := [⟨⟨32557695668583381,[0, 6, 2, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35328219510888410,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4171678858456143,[0, 6, 2, 10, 11, 8, 12]⟩,(.rotate 3 .terminal)⟩]
def t16277 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (2,1) (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (0,3) .done .done)))) .done) .done) .done))
def c27325 : Cut := ⟨27325,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-8159090380113836,0),(-8610882487532389,-409707950484612),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f27325 : AnnotatedLeaf := [⟨⟨22814542374089099,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32329750044698086,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16913301619140749,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27325 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (1,1) (.branch (0,1) (.branch (2,0) (.branch (0,3) .done (.branch (2,3) (.branch (1,2) .done .done) .done)) .done) .done) .done) .done) .done)
def c28585 : Cut := ⟨28585,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f28585 : AnnotatedLeaf := [⟨⟨20606701676541361,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10637800072465476,[0, 6, 2, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨40813092288921098,[6, 2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t28585 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (2,0) (.branch (0,1) (.branch (1,1) (.branch (1,3) (.branch (0,0) (.branch (2,3) .done .done) .done) .done) .done) .done) .done)))
def c29467 : Cut := ⟨29467,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29467 : AnnotatedLeaf := [⟨⟨10659019005659212,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨30204847256993331,[5, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31193727775275391,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29467 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,1) .done .done) .done))) .done))))
def c29615 : Cut := ⟨29615,[(3537118876014219,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,4303118106934412)]⟩
def f29615 : AnnotatedLeaf := [⟨⟨16751663105058779,[4, 0, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨30334533560381439,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24971397372487717,[5, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t29615 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done) .done)) .done) .done)
def cuts : List Cut := [c10853,c11656,c15935,c16277,c27325,c28585,c29467,c29615]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10853,t10853,c10853.box),(f11656,t11656,c11656.box),(f15935,t15935,c15935.box),(f16277,t16277,c16277.box),(f27325,t27325,c27325.box),(f28585,t28585,c28585.box),(f29467,t29467,c29467.box),(f29615,t29615,c29615.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10853 : FifthStrict.CornerKernel.rawCheck f10853 t10853 c10853.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10853 : StrictCut c10853 := physical c10853 f10853 t10853 check10853
theorem check11656 : FifthStrict.CornerKernel.rawCheck f11656 t11656 c11656.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11656 : StrictCut c11656 := physical c11656 f11656 t11656 check11656
theorem check15935 : FifthStrict.CornerKernel.rawCheck f15935 t15935 c15935.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15935 : StrictCut c15935 := physical c15935 f15935 t15935 check15935
theorem check16277 : FifthStrict.CornerKernel.rawCheck f16277 t16277 c16277.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16277 : StrictCut c16277 := physical c16277 f16277 t16277 check16277
theorem check27325 : FifthStrict.CornerKernel.rawCheck f27325 t27325 c27325.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27325 : StrictCut c27325 := physical c27325 f27325 t27325 check27325
theorem check28585 : FifthStrict.CornerKernel.rawCheck f28585 t28585 c28585.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28585 : StrictCut c28585 := physical c28585 f28585 t28585 check28585
theorem check29467 : FifthStrict.CornerKernel.rawCheck f29467 t29467 c29467.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29467 : StrictCut c29467 := physical c29467 f29467 t29467 check29467
theorem check29615 : FifthStrict.CornerKernel.rawCheck f29615 t29615 c29615.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29615 : StrictCut c29615 := physical c29615 f29615 t29615 check29615
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10853
  · exact area11656
  · exact area15935
  · exact area16277
  · exact area27325
  · exact area28585
  · exact area29467
  · exact area29615
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1016
