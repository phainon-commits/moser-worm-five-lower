import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0179
def c2364 : Cut := ⟨2364,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8072702332061615,-7803612254326228),(8159090380113834,9518938776799473),(-9956332876209325,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2364 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2364 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done)))
def c2374 : Cut := ⟨2374,[(0,1179039625338073),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(-1614540466412324,-1076360310941549)]⟩
def f2374 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2374 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)) .done)
def c2399 : Cut := ⟨2399,[(57772941641565597,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f2399 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2399 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)))
def c12230 : Cut := ⟨12230,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9111462269858231),(-1359848396685640,0),(-2152720621883098,-566049871116823)]⟩
def f12230 : AnnotatedLeaf := [⟨⟨72057594037927936,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩]
def t12230 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done) .done)
def c14463 : Cut := ⟨14463,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def f14463 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 6, 12]⟩,.terminal⟩]
def t14463 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))
def c15231 : Cut := ⟨15231,[(56593902016227524,58951981266903670),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f15231 : AnnotatedLeaf := [⟨⟨72057594037927936,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩]
def t15231 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done))
def c27761 : Cut := ⟨27761,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(8610882487532388,9687242798473936),(-6119317785085377,-5439393586742557),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f27761 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 12, 9, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩]
def t27761 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done) .done)
def c29859 : Cut := ⟨29859,[(66026219018932111,70742377520284405),(318340698841279812,339563412097365133),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f29859 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29859 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done))
def cuts : List Cut := [c2364,c2374,c2399,c12230,c14463,c15231,c27761,c29859]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2364,t2364,c2364.box),(f2374,t2374,c2374.box),(f2399,t2399,c2399.box),(f12230,t12230,c12230.box),(f14463,t14463,c14463.box),(f15231,t15231,c15231.box),(f27761,t27761,c27761.box),(f29859,t29859,c29859.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2364 : FifthStrict.CornerKernel.rawCheck f2364 t2364 c2364.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2364 : StrictCut c2364 := physical c2364 f2364 t2364 check2364
theorem check2374 : FifthStrict.CornerKernel.rawCheck f2374 t2374 c2374.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2374 : StrictCut c2374 := physical c2374 f2374 t2374 check2374
theorem check2399 : FifthStrict.CornerKernel.rawCheck f2399 t2399 c2399.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2399 : StrictCut c2399 := physical c2399 f2399 t2399 check2399
theorem check12230 : FifthStrict.CornerKernel.rawCheck f12230 t12230 c12230.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12230 : StrictCut c12230 := physical c12230 f12230 t12230 check12230
theorem check14463 : FifthStrict.CornerKernel.rawCheck f14463 t14463 c14463.box = true := check_of_batch batchCheckOK 4 rfl
theorem area14463 : StrictCut c14463 := physical c14463 f14463 t14463 check14463
theorem check15231 : FifthStrict.CornerKernel.rawCheck f15231 t15231 c15231.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15231 : StrictCut c15231 := physical c15231 f15231 t15231 check15231
theorem check27761 : FifthStrict.CornerKernel.rawCheck f27761 t27761 c27761.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27761 : StrictCut c27761 := physical c27761 f27761 t27761 check27761
theorem check29859 : FifthStrict.CornerKernel.rawCheck f29859 t29859 c29859.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29859 : StrictCut c29859 := physical c29859 f29859 t29859 check29859
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2364
  · exact area2374
  · exact area2399
  · exact area12230
  · exact area14463
  · exact area15231
  · exact area27761
  · exact area29859
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0179
