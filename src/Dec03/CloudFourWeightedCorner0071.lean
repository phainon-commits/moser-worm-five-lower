import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0071
def c29345 : Cut := ⟨29345,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]⟩
def f29345 : AnnotatedLeaf := [⟨⟨19936931003095732,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18175558344966759,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨33945104689865444,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t29345 : CornerProof.Search := (.branch (1,0) .done .done)
def c29407 : Cut := ⟨29407,[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,19037877553598947),(-8008332562731593,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f29407 : AnnotatedLeaf := [⟨⟨21425251352565954,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4596726213386767,[0, 7, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46035616471975213,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29407 : CornerProof.Search := (.branch (2,3) .done .done)
def c29447 : Cut := ⟨29447,[(4716158501352293,9432317002704587),(120262041784483484,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)]⟩
def f29447 : AnnotatedLeaf := [⟨⟨3193937723636407,[0, 2, 3, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27367508226789415,[0, 8, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨41496148087502112,[2, 3, 11, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩]
def t29447 : CornerProof.Search := (.branch (2,1) .done .done)
def c29474 : Cut := ⟨29474,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8839014578456656,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-4079545190056918,-2719696793371279),(-538180155470775,0)]⟩
def f29474 : AnnotatedLeaf := [⟨⟨20930114800893736,[4, 12, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27255825369156497,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23871653867877702,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩]
def t29474 : CornerProof.Search := (.branch (2,1) .done .done)
def c29482 : Cut := ⟨29482,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f29482 : AnnotatedLeaf := [⟨⟨31414167736050506,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25122940257357002,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15520486044520426,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t29482 : CornerProof.Search := (.branch (2,1) .done .done)
def c29567 : Cut := ⟨29567,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-433187917501870),(-5439393586742557,0),(0,2152720621883097)]⟩
def f29567 : AnnotatedLeaf := [⟨⟨16681577638630498,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1051751560661934,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨54324264838635503,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29567 : CornerProof.Search := (.branch (1,3) .done .done)
def c29610 : Cut := ⟨29610,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def f29610 : AnnotatedLeaf := [⟨⟨27161553454844545,[5, 2, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18730287698560136,[2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26165752884523253,[5, 12, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29610 : CornerProof.Search := (.branch (1,1) .done .done)
def c29629 : Cut := ⟨29629,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,0),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f29629 : AnnotatedLeaf := [⟨⟨7844541752528762,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27444513483962256,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36768538801436916,[2, 10, 1, 5, 0, 6]⟩,(.cut 2 4 true (.side 5 true) .terminal .terminal)⟩]
def t29629 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c29345,c29407,c29447,c29474,c29482,c29567,c29610,c29629]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29345,t29345,c29345.box),(f29407,t29407,c29407.box),(f29447,t29447,c29447.box),(f29474,t29474,c29474.box),(f29482,t29482,c29482.box),(f29567,t29567,c29567.box),(f29610,t29610,c29610.box),(f29629,t29629,c29629.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29345 : FifthStrict.CornerKernel.rawCheck f29345 t29345 c29345.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29345 : StrictCut c29345 := physical c29345 f29345 t29345 check29345
theorem check29407 : FifthStrict.CornerKernel.rawCheck f29407 t29407 c29407.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29407 : StrictCut c29407 := physical c29407 f29407 t29407 check29407
theorem check29447 : FifthStrict.CornerKernel.rawCheck f29447 t29447 c29447.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29447 : StrictCut c29447 := physical c29447 f29447 t29447 check29447
theorem check29474 : FifthStrict.CornerKernel.rawCheck f29474 t29474 c29474.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29474 : StrictCut c29474 := physical c29474 f29474 t29474 check29474
theorem check29482 : FifthStrict.CornerKernel.rawCheck f29482 t29482 c29482.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29482 : StrictCut c29482 := physical c29482 f29482 t29482 check29482
theorem check29567 : FifthStrict.CornerKernel.rawCheck f29567 t29567 c29567.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29567 : StrictCut c29567 := physical c29567 f29567 t29567 check29567
theorem check29610 : FifthStrict.CornerKernel.rawCheck f29610 t29610 c29610.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29610 : StrictCut c29610 := physical c29610 f29610 t29610 check29610
theorem check29629 : FifthStrict.CornerKernel.rawCheck f29629 t29629 c29629.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29629 : StrictCut c29629 := physical c29629 f29629 t29629 check29629
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29345
  · exact area29407
  · exact area29447
  · exact area29474
  · exact area29482
  · exact area29567
  · exact area29610
  · exact area29629
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0071
