import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0464
def c29279 : Cut := ⟨29279,[(0,9432317002704587),(116724922908469264,120262041784483484),(0,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29279 : AnnotatedLeaf := [⟨⟨15395267384020265,[0, 8, 5, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨56662326653907670,[0, 2, 5, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t29279 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def c29283 : Cut := ⟨29283,[(0,4716158501352293),(120262041784483484,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(1307291929466180,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f29283 : AnnotatedLeaf := [⟨⟨40166953243521786,[0, 8, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31890640794406149,[0, 9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29283 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done .done)))
def c29284 : Cut := ⟨29284,[(0,4716158501352293),(120262041784483484,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,10878787173485113),(4305441243766194,12916323731298582),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]⟩
def f29284 : AnnotatedLeaf := [⟨⟨56609272160627019,[9, 8, 3, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨15448321877300916,[9, 8, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t29284 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
def c29352 : Cut := ⟨29352,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f29352 : AnnotatedLeaf := [⟨⟨31620028572054304,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨40437565465873631,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29352 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) .done .done)))
def c29357 : Cut := ⟨29357,[(14148475504056880,15917034942063990),(152096111668611465,155633230544625685),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(8341792409797000,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def f29357 : AnnotatedLeaf := [⟨⟨50153945545130338,[8, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21903648492797597,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29357 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c29391 : Cut := ⟨29391,[(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,9518938776799473),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29391 : AnnotatedLeaf := [⟨⟨17524037574854629,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨54533556463073306,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t29391 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c29431 : Cut := ⟨29431,[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f29431 : AnnotatedLeaf := [⟨⟨12376195138485022,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨59681398899442913,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29431 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c29884 : Cut := ⟨29884,[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-13598483966856393),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f29884 : AnnotatedLeaf := [⟨⟨17300287792612569,[2, 7, 10, 1, 12, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨54757306245315366,[2, 7, 10, 1, 8, 12, 4, 0, 9, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t29884 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c29279,c29283,c29284,c29352,c29357,c29391,c29431,c29884]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29279,t29279,c29279.box),(f29283,t29283,c29283.box),(f29284,t29284,c29284.box),(f29352,t29352,c29352.box),(f29357,t29357,c29357.box),(f29391,t29391,c29391.box),(f29431,t29431,c29431.box),(f29884,t29884,c29884.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29279 : FifthStrict.CornerKernel.rawCheck f29279 t29279 c29279.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29279 : StrictCut c29279 := physical c29279 f29279 t29279 check29279
theorem check29283 : FifthStrict.CornerKernel.rawCheck f29283 t29283 c29283.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29283 : StrictCut c29283 := physical c29283 f29283 t29283 check29283
theorem check29284 : FifthStrict.CornerKernel.rawCheck f29284 t29284 c29284.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29284 : StrictCut c29284 := physical c29284 f29284 t29284 check29284
theorem check29352 : FifthStrict.CornerKernel.rawCheck f29352 t29352 c29352.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29352 : StrictCut c29352 := physical c29352 f29352 t29352 check29352
theorem check29357 : FifthStrict.CornerKernel.rawCheck f29357 t29357 c29357.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29357 : StrictCut c29357 := physical c29357 f29357 t29357 check29357
theorem check29391 : FifthStrict.CornerKernel.rawCheck f29391 t29391 c29391.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29391 : StrictCut c29391 := physical c29391 f29391 t29391 check29391
theorem check29431 : FifthStrict.CornerKernel.rawCheck f29431 t29431 c29431.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29431 : StrictCut c29431 := physical c29431 f29431 t29431 check29431
theorem check29884 : FifthStrict.CornerKernel.rawCheck f29884 t29884 c29884.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29884 : StrictCut c29884 := physical c29884 f29884 t29884 check29884
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29279
  · exact area29283
  · exact area29284
  · exact area29352
  · exact area29357
  · exact area29391
  · exact area29431
  · exact area29884
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0464
