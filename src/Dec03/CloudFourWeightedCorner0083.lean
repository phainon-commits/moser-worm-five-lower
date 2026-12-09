import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0083
def c34340 : Cut := ⟨34340,[(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(679924198342819,1019886297514229),(8610882487532388,9687242798473936),(-3739583090885509,-3399620991714099),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f34340 : AnnotatedLeaf := [⟨⟨23694968983889704,[7, 0, 9, 2, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨25079595067447802,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23283029986590429,[7, 12, 0, 9, 2, 3, 10, 1, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34340 : CornerProof.Search := (.branch (2,0) .done .done)
def c34363 : Cut := ⟨34363,[(4716158501352293,5895198126690366),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-679924198342820,0),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(11839963420357033,12109053498092420),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f34363 : AnnotatedLeaf := [⟨⟨6778380841579854,[0, 9, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13973774904585480,[4, 7, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨51305438291762601,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t34363 : CornerProof.Search := (.branch (2,3) .done .done)
def c34391 : Cut := ⟨34391,[(9432317002704587,10611356628042660),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2039772595028460,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f34391 : AnnotatedLeaf := [⟨⟨15643829550250939,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨4815590418695462,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨51598174068981534,[0, 9, 8, 1, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩]
def t34391 : CornerProof.Search := (.branch (1,0) .done .done)
def c34538 : Cut := ⟨34538,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]⟩
def f34538 : AnnotatedLeaf := [⟨⟨4486772233607600,[11, 7, 8, 12, 1, 3, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30983451249908948,[11, 0, 7, 8, 1, 3, 6, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36587370554411386,[11, 7, 8, 1, 6, 4, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t34538 : CornerProof.Search := (.branch (0,1) .done .done)
def c34825 : Cut := ⟨34825,[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16269744366091316,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34825 : AnnotatedLeaf := [⟨⟨38081651291887643,[0, 5, 6, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨987493986057581,[6, 7, 10, 1, 12, 0, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨32988448759982710,[9, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t34825 : CornerProof.Search := (.branch (1,3) .done .done)
def c34916 : Cut := ⟨34916,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f34916 : AnnotatedLeaf := [⟨⟨22749552477104787,[9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨22324424417668841,[4, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨26983617143154306,[4, 9, 6, 2, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t34916 : CornerProof.Search := (.branch (1,3) .done .done)
def c35222 : Cut := ⟨35222,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f35222 : AnnotatedLeaf := [⟨⟨64164695723232470,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨1132567035730983,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6760331278964481,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t35222 : CornerProof.Search := (.branch (2,1) .done .done)
def c35276 : Cut := ⟨35276,[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,8842797190035550),(2719696793371278,3059658892542687),(-10359967992812406,-10225422953944712),(-1699810495857050,-1359848396685640),(-11301783264886261,-11167238226018568),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35276 : AnnotatedLeaf := [⟨⟨9504956469050775,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7718724517439469,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨54833913051437690,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35276 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c34340,c34363,c34391,c34538,c34825,c34916,c35222,c35276]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34340,t34340,c34340.box),(f34363,t34363,c34363.box),(f34391,t34391,c34391.box),(f34538,t34538,c34538.box),(f34825,t34825,c34825.box),(f34916,t34916,c34916.box),(f35222,t35222,c35222.box),(f35276,t35276,c35276.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34340 : FifthStrict.CornerKernel.rawCheck f34340 t34340 c34340.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34340 : StrictCut c34340 := physical c34340 f34340 t34340 check34340
theorem check34363 : FifthStrict.CornerKernel.rawCheck f34363 t34363 c34363.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34363 : StrictCut c34363 := physical c34363 f34363 t34363 check34363
theorem check34391 : FifthStrict.CornerKernel.rawCheck f34391 t34391 c34391.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34391 : StrictCut c34391 := physical c34391 f34391 t34391 check34391
theorem check34538 : FifthStrict.CornerKernel.rawCheck f34538 t34538 c34538.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34538 : StrictCut c34538 := physical c34538 f34538 t34538 check34538
theorem check34825 : FifthStrict.CornerKernel.rawCheck f34825 t34825 c34825.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34825 : StrictCut c34825 := physical c34825 f34825 t34825 check34825
theorem check34916 : FifthStrict.CornerKernel.rawCheck f34916 t34916 c34916.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34916 : StrictCut c34916 := physical c34916 f34916 t34916 check34916
theorem check35222 : FifthStrict.CornerKernel.rawCheck f35222 t35222 c35222.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35222 : StrictCut c35222 := physical c35222 f35222 t35222 check35222
theorem check35276 : FifthStrict.CornerKernel.rawCheck f35276 t35276 c35276.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35276 : StrictCut c35276 := physical c35276 f35276 t35276 check35276
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34340
  · exact area34363
  · exact area34391
  · exact area34538
  · exact area34825
  · exact area34916
  · exact area35222
  · exact area35276
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0083
