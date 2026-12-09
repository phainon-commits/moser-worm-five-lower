import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0342
def c21211 : Cut := ⟨21211,[(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-12217953779673972,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]⟩
def f21211 : AnnotatedLeaf := [⟨⟨22845827210192809,[4, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14239433685989808,[4, 8, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18362884833225382,[4, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16609448308519934,[4, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21211 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) .done .done))
def c21292 : Cut := ⟨21292,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]⟩
def f21292 : AnnotatedLeaf := [⟨⟨2640194785178103,[0, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37809878293753442,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21373919035782809,[0, 2, 3, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10233601923213580,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21292 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c21293 : Cut := ⟨21293,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f21293 : AnnotatedLeaf := [⟨⟨2640194785178103,[0, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨37809878293753442,[0, 8, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨21373919035782809,[0, 2, 3, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨10233601923213580,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21293 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c21297 : Cut := ⟨21297,[(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21297 : AnnotatedLeaf := [⟨⟨1751131616691520,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4879210716989895,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨51727955848681742,[0, 9, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13699295855564778,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21297 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c21316 : Cut := ⟨21316,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21316 : AnnotatedLeaf := [⟨⟨24924391537765797,[0, 2, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6736039511092791,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨18657588629089794,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨21739574359979552,[0, 8, 5, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t21316 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c21417 : Cut := ⟨21417,[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11185506807691017),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]⟩
def f21417 : AnnotatedLeaf := [⟨⟨6478122035370579,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28614119087221970,[0, 2, 5, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6899017071444767,[0, 8, 3, 11, 4, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30066335843890617,[4, 0, 8, 3, 11, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t21417 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c21547 : Cut := ⟨21547,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,10628281109540078),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,6458161865649291)]⟩
def f21547 : AnnotatedLeaf := [⟨⟨9311933702231150,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10789175484848417,[2, 7, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29571505825223437,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22384979025624930,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t21547 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c21757 : Cut := ⟨21757,[(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,16145404664123228),(0,5439393586742556),(1434115456700755,4305441243766194)]⟩
def f21757 : AnnotatedLeaf := [⟨⟨19736363734122742,[0, 9, 1, 3, 5, 6, 12]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10810439248503445,[0, 9, 2, 1, 3, 5, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11977484257714508,[0, 10, 1, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29533306797587238,[0, 7, 1, 3, 11, 5, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t21757 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done .done) .done)
def cuts : List Cut := [c21211,c21292,c21293,c21297,c21316,c21417,c21547,c21757]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21211,t21211,c21211.box),(f21292,t21292,c21292.box),(f21293,t21293,c21293.box),(f21297,t21297,c21297.box),(f21316,t21316,c21316.box),(f21417,t21417,c21417.box),(f21547,t21547,c21547.box),(f21757,t21757,c21757.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21211 : FifthStrict.CornerKernel.rawCheck f21211 t21211 c21211.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21211 : StrictCut c21211 := physical c21211 f21211 t21211 check21211
theorem check21292 : FifthStrict.CornerKernel.rawCheck f21292 t21292 c21292.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21292 : StrictCut c21292 := physical c21292 f21292 t21292 check21292
theorem check21293 : FifthStrict.CornerKernel.rawCheck f21293 t21293 c21293.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21293 : StrictCut c21293 := physical c21293 f21293 t21293 check21293
theorem check21297 : FifthStrict.CornerKernel.rawCheck f21297 t21297 c21297.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21297 : StrictCut c21297 := physical c21297 f21297 t21297 check21297
theorem check21316 : FifthStrict.CornerKernel.rawCheck f21316 t21316 c21316.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21316 : StrictCut c21316 := physical c21316 f21316 t21316 check21316
theorem check21417 : FifthStrict.CornerKernel.rawCheck f21417 t21417 c21417.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21417 : StrictCut c21417 := physical c21417 f21417 t21417 check21417
theorem check21547 : FifthStrict.CornerKernel.rawCheck f21547 t21547 c21547.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21547 : StrictCut c21547 := physical c21547 f21547 t21547 check21547
theorem check21757 : FifthStrict.CornerKernel.rawCheck f21757 t21757 c21757.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21757 : StrictCut c21757 := physical c21757 f21757 t21757 check21757
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21211
  · exact area21292
  · exact area21293
  · exact area21297
  · exact area21316
  · exact area21417
  · exact area21547
  · exact area21757
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0342
