import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0141
def c2225 : Cut := ⟨2225,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6273231815158473,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2225 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2225 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))
def c2226 : Cut := ⟨2226,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(1699810495857048,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6249653849813322,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2226 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2226 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))
def c2227 : Cut := ⟨2227,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(2039772595028458,2379734694199868),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6224982770766617,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2227 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2227 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))
def c2265 : Cut := ⟨2265,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-3059658892542689,-2719696793371279),(-2152720621883098,0)]⟩
def f2265 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2265 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
def c2283 : Cut := ⟨2283,[(14148475504056880,16506554754733027),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f2283 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2283 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done))
def c2308 : Cut := ⟨2308,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-11459066257696607,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f2308 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2308 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (0,1) .done .done) .done)))
def c2312 : Cut := ⟨2312,[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(16318180760227669,21757574346970226),(-12817277685989690,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]⟩
def f2312 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 11, 1, 8, 4]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩]
def t2312 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done .done)) .done) .done)
def c2331 : Cut := ⟨2331,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2880276781396830)]⟩
def f2331 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t2331 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (2,1) .done .done))))
def cuts : List Cut := [c2225,c2226,c2227,c2265,c2283,c2308,c2312,c2331]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2225,t2225,c2225.box),(f2226,t2226,c2226.box),(f2227,t2227,c2227.box),(f2265,t2265,c2265.box),(f2283,t2283,c2283.box),(f2308,t2308,c2308.box),(f2312,t2312,c2312.box),(f2331,t2331,c2331.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2225 : FifthStrict.CornerKernel.rawCheck f2225 t2225 c2225.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2225 : StrictCut c2225 := physical c2225 f2225 t2225 check2225
theorem check2226 : FifthStrict.CornerKernel.rawCheck f2226 t2226 c2226.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2226 : StrictCut c2226 := physical c2226 f2226 t2226 check2226
theorem check2227 : FifthStrict.CornerKernel.rawCheck f2227 t2227 c2227.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2227 : StrictCut c2227 := physical c2227 f2227 t2227 check2227
theorem check2265 : FifthStrict.CornerKernel.rawCheck f2265 t2265 c2265.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2265 : StrictCut c2265 := physical c2265 f2265 t2265 check2265
theorem check2283 : FifthStrict.CornerKernel.rawCheck f2283 t2283 c2283.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2283 : StrictCut c2283 := physical c2283 f2283 t2283 check2283
theorem check2308 : FifthStrict.CornerKernel.rawCheck f2308 t2308 c2308.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2308 : StrictCut c2308 := physical c2308 f2308 t2308 check2308
theorem check2312 : FifthStrict.CornerKernel.rawCheck f2312 t2312 c2312.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2312 : StrictCut c2312 := physical c2312 f2312 t2312 check2312
theorem check2331 : FifthStrict.CornerKernel.rawCheck f2331 t2331 c2331.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2331 : StrictCut c2331 := physical c2331 f2331 t2331 check2331
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2225
  · exact area2226
  · exact area2227
  · exact area2265
  · exact area2283
  · exact area2308
  · exact area2312
  · exact area2331
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0141
