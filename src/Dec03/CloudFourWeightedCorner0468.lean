import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0468
def c32204 : Cut := ⟨32204,[(66026219018932111,70742377520284405),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(2039772595028458,2719696793371278),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f32204 : AnnotatedLeaf := [⟨⟨38340890231826917,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33716703806101018,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32204 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (0,1) .done .done) .done) .done)
def c32256 : Cut := ⟨32256,[(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f32256 : AnnotatedLeaf := [⟨⟨20642187066636983,[4, 9, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51415406971290952,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t32256 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)
def c32261 : Cut := ⟨32261,[(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-1391521492288996,0),(-21757574346970227,-10878787173485114),(-6108117603028084,0),(-8159090380113836,-5439393586742557),(4305441243766194,6204013290325639)]⟩
def f32261 : AnnotatedLeaf := [⟨⟨36626075858703295,[4, 0, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35431518179224640,[11, 5, 6, 12, 1, 10]⟩,.terminal⟩]
def t32261 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done))
def c32342 : Cut := ⟨32342,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32342 : AnnotatedLeaf := [⟨⟨4463146710250385,[4, 7, 0, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨67594447327677550,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32342 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def c32355 : Cut := ⟨32355,[(2358079250676146,4716158501352293),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9149062643003162),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3741195694804081)]⟩
def f32355 : AnnotatedLeaf := [⟨⟨1678611412899868,[4, 7, 2, 8, 10, 1]⟩,.terminal⟩,⟨⟨70378982625028067,[4, 7, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32355 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c32356 : Cut := ⟨32356,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f32356 : AnnotatedLeaf := [⟨⟨46918884768749267,[4, 7, 9, 2, 8, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25138709269178668,[4, 7, 9, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32356 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c32389 : Cut := ⟨32389,[(66026219018932111,75458536021636699),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-12704674724938500,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f32389 : AnnotatedLeaf := [⟨⟨36225520375583004,[4, 7, 8, 2, 1, 11, 6]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 2 true (.side 8 true) .terminal .terminal) .terminal)⟩,⟨⟨35832073662344931,[8, 10, 1, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t32389 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done .done)))
def c32479 : Cut := ⟨32479,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def f32479 : AnnotatedLeaf := [⟨⟨31510079924537096,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40547514113390839,[7, 12, 0, 2, 5, 1, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t32479 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done))
def cuts : List Cut := [c32204,c32256,c32261,c32342,c32355,c32356,c32389,c32479]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32204,t32204,c32204.box),(f32256,t32256,c32256.box),(f32261,t32261,c32261.box),(f32342,t32342,c32342.box),(f32355,t32355,c32355.box),(f32356,t32356,c32356.box),(f32389,t32389,c32389.box),(f32479,t32479,c32479.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32204 : FifthStrict.CornerKernel.rawCheck f32204 t32204 c32204.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32204 : StrictCut c32204 := physical c32204 f32204 t32204 check32204
theorem check32256 : FifthStrict.CornerKernel.rawCheck f32256 t32256 c32256.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32256 : StrictCut c32256 := physical c32256 f32256 t32256 check32256
theorem check32261 : FifthStrict.CornerKernel.rawCheck f32261 t32261 c32261.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32261 : StrictCut c32261 := physical c32261 f32261 t32261 check32261
theorem check32342 : FifthStrict.CornerKernel.rawCheck f32342 t32342 c32342.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32342 : StrictCut c32342 := physical c32342 f32342 t32342 check32342
theorem check32355 : FifthStrict.CornerKernel.rawCheck f32355 t32355 c32355.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32355 : StrictCut c32355 := physical c32355 f32355 t32355 check32355
theorem check32356 : FifthStrict.CornerKernel.rawCheck f32356 t32356 c32356.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32356 : StrictCut c32356 := physical c32356 f32356 t32356 check32356
theorem check32389 : FifthStrict.CornerKernel.rawCheck f32389 t32389 c32389.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32389 : StrictCut c32389 := physical c32389 f32389 t32389 check32389
theorem check32479 : FifthStrict.CornerKernel.rawCheck f32479 t32479 c32479.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32479 : StrictCut c32479 := physical c32479 f32479 t32479 check32479
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32204
  · exact area32256
  · exact area32261
  · exact area32342
  · exact area32355
  · exact area32356
  · exact area32389
  · exact area32479
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0468
