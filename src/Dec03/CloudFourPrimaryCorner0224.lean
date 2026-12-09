import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0224
def c2173 : Cut := ⟨2173,[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-8610882487532389,-6429775497053989),(-16318180760227671,-10878787173485114),(-15636843782681745,-12916323731298583),(0,1359848396685639),(-4305441243766195,-718368816273897)]⟩
def f2173 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t2173 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)) .done)) .done)
def c2199 : Cut := ⟨2199,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-8610882487532389,-5343332887554654),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(-1076360310941549,-538180155470775)]⟩
def f2199 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩]
def t2199 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done) .done) .done))
def c2316 : Cut := ⟨2316,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-10484270404975578,-9090565567587232),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,-962523003304489)]⟩
def f2316 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t2316 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done))) .done) .done))
def c20712 : Cut := ⟨20712,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f20712 : AnnotatedLeaf := [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩]
def t20712 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)) .done)) .done)
def c27652 : Cut := ⟨27652,[(66026219018932111,70742377520284405),(0,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-5439393586742557),(-14931847414709406,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]⟩
def f27652 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 7, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩]
def t27652 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,2) (.branch (2,0) .done .done) .done)) .done) .done)) .done)
def c32463 : Cut := ⟨32463,[(11790396253380733,14148475504056880),(123799160660497704,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]⟩
def f32463 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t32463 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done) .done)))
def c4198 : Cut := ⟨4198,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4198 : AnnotatedLeaf := [⟨⟨6772020648147200,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨65285573389780736,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t4198 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)))))
def c18552 : Cut := ⟨18552,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-8449118953524764,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18552 : AnnotatedLeaf := [⟨⟨29798905089281024,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨42258688948646912,[0, 2, 7, 10, 11, 1, 5]⟩,.terminal⟩]
def t18552 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done))))) .done)
def cuts : List Cut := [c2173,c2199,c2316,c20712,c27652,c32463,c4198,c18552]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2173,t2173,c2173.box),(f2199,t2199,c2199.box),(f2316,t2316,c2316.box),(f20712,t20712,c20712.box),(f27652,t27652,c27652.box),(f32463,t32463,c32463.box),(f4198,t4198,c4198.box),(f18552,t18552,c18552.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2173 : FifthStrict.CornerKernel.rawCheck f2173 t2173 c2173.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2173 : StrictCut c2173 := physical c2173 f2173 t2173 check2173
theorem check2199 : FifthStrict.CornerKernel.rawCheck f2199 t2199 c2199.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2199 : StrictCut c2199 := physical c2199 f2199 t2199 check2199
theorem check2316 : FifthStrict.CornerKernel.rawCheck f2316 t2316 c2316.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2316 : StrictCut c2316 := physical c2316 f2316 t2316 check2316
theorem check20712 : FifthStrict.CornerKernel.rawCheck f20712 t20712 c20712.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20712 : StrictCut c20712 := physical c20712 f20712 t20712 check20712
theorem check27652 : FifthStrict.CornerKernel.rawCheck f27652 t27652 c27652.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27652 : StrictCut c27652 := physical c27652 f27652 t27652 check27652
theorem check32463 : FifthStrict.CornerKernel.rawCheck f32463 t32463 c32463.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32463 : StrictCut c32463 := physical c32463 f32463 t32463 check32463
theorem check4198 : FifthStrict.CornerKernel.rawCheck f4198 t4198 c4198.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4198 : StrictCut c4198 := physical c4198 f4198 t4198 check4198
theorem check18552 : FifthStrict.CornerKernel.rawCheck f18552 t18552 c18552.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18552 : StrictCut c18552 := physical c18552 f18552 t18552 check18552
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2173
  · exact area2199
  · exact area2316
  · exact area20712
  · exact area27652
  · exact area32463
  · exact area4198
  · exact area18552
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0224
