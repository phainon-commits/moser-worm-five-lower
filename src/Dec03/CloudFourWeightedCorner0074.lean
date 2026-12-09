import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0074
def c30453 : Cut := ⟨30453,[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17023909953931375,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f30453 : AnnotatedLeaf := [⟨⟨19123220334192054,[4, 9, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9613142371645033,[0, 9, 2, 6, 1, 11, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43321231332090847,[2, 6, 10, 1, 7, 4, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30453 : CornerProof.Search := (.branch (1,0) .done .done)
def c30487 : Cut := ⟨30487,[(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f30487 : AnnotatedLeaf := [⟨⟨27994755387543553,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20078079435909858,[0, 5, 1, 11, 6, 4, 8, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23984759214474524,[0, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30487 : CornerProof.Search := (.branch (0,3) .done .done)
def c30671 : Cut := ⟨30671,[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17122865927247721,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f30671 : AnnotatedLeaf := [⟨⟨7410149688417465,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨53082597687881373,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11564846661629096,[2, 10, 1, 6, 12, 0, 9]⟩,(.rotate 6 .terminal)⟩]
def t30671 : CornerProof.Search := (.branch (1,0) .done .done)
def c30673 : Cut := ⟨30673,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f30673 : AnnotatedLeaf := [⟨⟨58182616868182294,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5045283943639334,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8829693226106306,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t30673 : CornerProof.Search := (.branch (2,3) .done .done)
def c30682 : Cut := ⟨30682,[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30682 : AnnotatedLeaf := [⟨⟨32614465163182252,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32985199250721976,[0, 9, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6457929624023707,[4, 7, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t30682 : CornerProof.Search := (.branch (1,1) .done .done)
def c31030 : Cut := ⟨31030,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f31030 : AnnotatedLeaf := [⟨⟨37128850587401127,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10956198862932841,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23972544587593967,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31030 : CornerProof.Search := (.branch (0,1) .done .done)
def c31124 : Cut := ⟨31124,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,12916323731298582),(-10878787173485114,0),(-2152720621883098,0)]⟩
def f31124 : AnnotatedLeaf := [⟨⟨10516304905441830,[9, 2, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34111257828386672,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27430031304099433,[9, 7, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t31124 : CornerProof.Search := (.branch (1,0) .done .done)
def c31173 : Cut := ⟨31173,[(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12676534793314809),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(349692621562302,2152720621883097)]⟩
def f31173 : AnnotatedLeaf := [⟨⟨1222903623763700,[4, 0, 9, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37994903099980421,[5, 0, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32839787314183814,[9, 2, 7, 1, 11, 8, 5, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t31173 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c30453,c30487,c30671,c30673,c30682,c31030,c31124,c31173]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30453,t30453,c30453.box),(f30487,t30487,c30487.box),(f30671,t30671,c30671.box),(f30673,t30673,c30673.box),(f30682,t30682,c30682.box),(f31030,t31030,c31030.box),(f31124,t31124,c31124.box),(f31173,t31173,c31173.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30453 : FifthStrict.CornerKernel.rawCheck f30453 t30453 c30453.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30453 : StrictCut c30453 := physical c30453 f30453 t30453 check30453
theorem check30487 : FifthStrict.CornerKernel.rawCheck f30487 t30487 c30487.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30487 : StrictCut c30487 := physical c30487 f30487 t30487 check30487
theorem check30671 : FifthStrict.CornerKernel.rawCheck f30671 t30671 c30671.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30671 : StrictCut c30671 := physical c30671 f30671 t30671 check30671
theorem check30673 : FifthStrict.CornerKernel.rawCheck f30673 t30673 c30673.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30673 : StrictCut c30673 := physical c30673 f30673 t30673 check30673
theorem check30682 : FifthStrict.CornerKernel.rawCheck f30682 t30682 c30682.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30682 : StrictCut c30682 := physical c30682 f30682 t30682 check30682
theorem check31030 : FifthStrict.CornerKernel.rawCheck f31030 t31030 c31030.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31030 : StrictCut c31030 := physical c31030 f31030 t31030 check31030
theorem check31124 : FifthStrict.CornerKernel.rawCheck f31124 t31124 c31124.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31124 : StrictCut c31124 := physical c31124 f31124 t31124 check31124
theorem check31173 : FifthStrict.CornerKernel.rawCheck f31173 t31173 c31173.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31173 : StrictCut c31173 := physical c31173 f31173 t31173 check31173
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30453
  · exact area30487
  · exact area30671
  · exact area30673
  · exact area30682
  · exact area31030
  · exact area31124
  · exact area31173
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0074
