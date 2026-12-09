import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0178
def c2183 : Cut := ⟨2183,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-5112711476972357),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2183 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t2183 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)) .done)
def c2214 : Cut := ⟨2214,[(9432317002704587,11790396253380733),(367860363105478894,374934600857507334),(0,14148475504056880),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,679924198342819),(0,4305441243766194)]⟩
def f2214 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2214 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))) .done)
def c2228 : Cut := ⟨2228,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9956332876209325,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f2228 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2228 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) .done .done)))) .done)
def c2242 : Cut := ⟨2242,[(14148475504056880,15327515129394953),(374934600857507334,382008838609535774),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f2242 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2242 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,0) .done .done) .done))) .done)
def c2260 : Cut := ⟨2260,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(2719696793371278,4079545190056917),(-9405223066352355,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2623975845739266),(-2152720621883098,-1243074201659579)]⟩
def f2260 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩]
def t2260 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) .done))
def c2274 : Cut := ⟨2274,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-10550881165480179,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195)]⟩
def f2274 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2274 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done))
def c2281 : Cut := ⟨2281,[(9432317002704587,11790396253380733),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(8610882487532388,12916323731298582),(0,5439393586742556),(4350228641340468,8610882487532388),(-3399620991714099,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2281 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t2281 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done) .done))
def c2300 : Cut := ⟨2300,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2300 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t2300 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done))
def cuts : List Cut := [c2183,c2214,c2228,c2242,c2260,c2274,c2281,c2300]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2183,t2183,c2183.box),(f2214,t2214,c2214.box),(f2228,t2228,c2228.box),(f2242,t2242,c2242.box),(f2260,t2260,c2260.box),(f2274,t2274,c2274.box),(f2281,t2281,c2281.box),(f2300,t2300,c2300.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2183 : FifthStrict.CornerKernel.rawCheck f2183 t2183 c2183.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2183 : StrictCut c2183 := physical c2183 f2183 t2183 check2183
theorem check2214 : FifthStrict.CornerKernel.rawCheck f2214 t2214 c2214.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2214 : StrictCut c2214 := physical c2214 f2214 t2214 check2214
theorem check2228 : FifthStrict.CornerKernel.rawCheck f2228 t2228 c2228.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2228 : StrictCut c2228 := physical c2228 f2228 t2228 check2228
theorem check2242 : FifthStrict.CornerKernel.rawCheck f2242 t2242 c2242.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2242 : StrictCut c2242 := physical c2242 f2242 t2242 check2242
theorem check2260 : FifthStrict.CornerKernel.rawCheck f2260 t2260 c2260.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2260 : StrictCut c2260 := physical c2260 f2260 t2260 check2260
theorem check2274 : FifthStrict.CornerKernel.rawCheck f2274 t2274 c2274.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2274 : StrictCut c2274 := physical c2274 f2274 t2274 check2274
theorem check2281 : FifthStrict.CornerKernel.rawCheck f2281 t2281 c2281.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2281 : StrictCut c2281 := physical c2281 f2281 t2281 check2281
theorem check2300 : FifthStrict.CornerKernel.rawCheck f2300 t2300 c2300.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2300 : StrictCut c2300 := physical c2300 f2300 t2300 check2300
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2183
  · exact area2214
  · exact area2228
  · exact area2242
  · exact area2260
  · exact area2274
  · exact area2281
  · exact area2300
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0178
