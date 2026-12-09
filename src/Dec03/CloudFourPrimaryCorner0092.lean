import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0092
def c2310 : Cut := ⟨2310,[(66026219018932111,70742377520284405),(350174768725407793,351059048444411348),(0,3537118876014220),(19037877553598947,20397725950284586),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f2310 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t2310 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,1) .done .done)))
def c2322 : Cut := ⟨2322,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,7958517471031995),(14958332363542030,16318180760227669),(-9956332876209325,-9687242798473938),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]⟩
def f2322 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t2322 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c2323 : Cut := ⟨2323,[(68384298269608258,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(19037877553598947,19717801751941766),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2323 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2323 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c2329 : Cut := ⟨2329,[(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,5609374636328260),(-1076360310941549,0)]⟩
def f2329 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2329 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c2358 : Cut := ⟨2358,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(5099431487571146,5439393586742556),(-11722048373473369,-10807720371365206),(4079545190056917,5386882335663358),(-3229080932824647,-2478040482838011)]⟩
def f2358 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩]
def t2358 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))
def c2360 : Cut := ⟨2360,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-806205582254251)]⟩
def f2360 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t2360 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c2378 : Cut := ⟨2378,[(9432317002704587,10611356628042660),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6549587099812733,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f2378 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2378 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c2380 : Cut := ⟨2380,[(9432317002704587,10611356628042660),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(7139248082767964,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f2380 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2380 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c2310,c2322,c2323,c2329,c2358,c2360,c2378,c2380]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2310,t2310,c2310.box),(f2322,t2322,c2322.box),(f2323,t2323,c2323.box),(f2329,t2329,c2329.box),(f2358,t2358,c2358.box),(f2360,t2360,c2360.box),(f2378,t2378,c2378.box),(f2380,t2380,c2380.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2310 : FifthStrict.CornerKernel.rawCheck f2310 t2310 c2310.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2310 : StrictCut c2310 := physical c2310 f2310 t2310 check2310
theorem check2322 : FifthStrict.CornerKernel.rawCheck f2322 t2322 c2322.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2322 : StrictCut c2322 := physical c2322 f2322 t2322 check2322
theorem check2323 : FifthStrict.CornerKernel.rawCheck f2323 t2323 c2323.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2323 : StrictCut c2323 := physical c2323 f2323 t2323 check2323
theorem check2329 : FifthStrict.CornerKernel.rawCheck f2329 t2329 c2329.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2329 : StrictCut c2329 := physical c2329 f2329 t2329 check2329
theorem check2358 : FifthStrict.CornerKernel.rawCheck f2358 t2358 c2358.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2358 : StrictCut c2358 := physical c2358 f2358 t2358 check2358
theorem check2360 : FifthStrict.CornerKernel.rawCheck f2360 t2360 c2360.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2360 : StrictCut c2360 := physical c2360 f2360 t2360 check2360
theorem check2378 : FifthStrict.CornerKernel.rawCheck f2378 t2378 c2378.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2378 : StrictCut c2378 := physical c2378 f2378 t2378 check2378
theorem check2380 : FifthStrict.CornerKernel.rawCheck f2380 t2380 c2380.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2380 : StrictCut c2380 := physical c2380 f2380 t2380 check2380
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2310
  · exact area2322
  · exact area2323
  · exact area2329
  · exact area2358
  · exact area2360
  · exact area2378
  · exact area2380
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0092
