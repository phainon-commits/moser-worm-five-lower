import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0059
def c20834 : Cut := ⟨20834,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f20834 : AnnotatedLeaf := [⟨⟨19736225599714971,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18504264048150327,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33817104390062636,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20834 : CornerProof.Search := (.branch (1,1) .done .done)
def c20913 : Cut := ⟨20913,[(11790396253380733,14148475504056880),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]⟩
def f20913 : AnnotatedLeaf := [⟨⟨16107209887885078,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20613092011604319,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35337292138438538,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20913 : CornerProof.Search := (.branch (0,3) .done .done)
def c20957 : Cut := ⟨20957,[(56593902016227524,61310060517579817),(14148475504056880,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f20957 : AnnotatedLeaf := [⟨⟨32443813757295613,[2, 10, 1, 4, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36393615898609118,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3220164382023204,[4, 2, 10, 1, 11]⟩,.terminal⟩]
def t20957 : CornerProof.Search := (.branch (2,3) .done .done)
def c20981 : Cut := ⟨20981,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f20981 : AnnotatedLeaf := [⟨⟨38625724461514027,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12643917779258352,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨20787951797155555,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20981 : CornerProof.Search := (.branch (0,1) .done .done)
def c21022 : Cut := ⟨21022,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21022 : AnnotatedLeaf := [⟨⟨38830192025106910,[4, 0, 9, 5, 6, 1, 11, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨4888297246767374,[4, 0, 9, 5, 6, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28339104766053650,[2, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t21022 : CornerProof.Search := (.branch (1,0) .done .done)
def c21027 : Cut := ⟨21027,[(63668139768255964,66026219018932111),(28296951008113761,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12916323731298583,-11839963420357035),(-20397725950284588,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]⟩
def f21027 : AnnotatedLeaf := [⟨⟨3072716314050312,[2, 1, 11, 7, 12, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13739027476168569,[4, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨55245850247709054,[4, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21027 : CornerProof.Search := (.branch (1,3) .done .done)
def c21031 : Cut := ⟨21031,[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f21031 : AnnotatedLeaf := [⟨⟨1458988008780390,[0, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32675446640325422,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37923159388822122,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21031 : CornerProof.Search := (.branch (1,3) .done .done)
def c21035 : Cut := ⟨21035,[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f21035 : AnnotatedLeaf := [⟨⟨1458988008780390,[0, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32675446640325422,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37923159388822122,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21035 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c20834,c20913,c20957,c20981,c21022,c21027,c21031,c21035]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20834,t20834,c20834.box),(f20913,t20913,c20913.box),(f20957,t20957,c20957.box),(f20981,t20981,c20981.box),(f21022,t21022,c21022.box),(f21027,t21027,c21027.box),(f21031,t21031,c21031.box),(f21035,t21035,c21035.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20834 : FifthStrict.CornerKernel.rawCheck f20834 t20834 c20834.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20834 : StrictCut c20834 := physical c20834 f20834 t20834 check20834
theorem check20913 : FifthStrict.CornerKernel.rawCheck f20913 t20913 c20913.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20913 : StrictCut c20913 := physical c20913 f20913 t20913 check20913
theorem check20957 : FifthStrict.CornerKernel.rawCheck f20957 t20957 c20957.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20957 : StrictCut c20957 := physical c20957 f20957 t20957 check20957
theorem check20981 : FifthStrict.CornerKernel.rawCheck f20981 t20981 c20981.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20981 : StrictCut c20981 := physical c20981 f20981 t20981 check20981
theorem check21022 : FifthStrict.CornerKernel.rawCheck f21022 t21022 c21022.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21022 : StrictCut c21022 := physical c21022 f21022 t21022 check21022
theorem check21027 : FifthStrict.CornerKernel.rawCheck f21027 t21027 c21027.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21027 : StrictCut c21027 := physical c21027 f21027 t21027 check21027
theorem check21031 : FifthStrict.CornerKernel.rawCheck f21031 t21031 c21031.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21031 : StrictCut c21031 := physical c21031 f21031 t21031 check21031
theorem check21035 : FifthStrict.CornerKernel.rawCheck f21035 t21035 c21035.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21035 : StrictCut c21035 := physical c21035 f21035 t21035 check21035
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20834
  · exact area20913
  · exact area20957
  · exact area20981
  · exact area21022
  · exact area21027
  · exact area21031
  · exact area21035
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0059
