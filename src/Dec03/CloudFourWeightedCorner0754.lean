import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0754
def c29140 : Cut := ⟨29140,[(56593902016227524,58951981266903670),(148558992792597245,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f29140 : AnnotatedLeaf := [⟨⟨4802169326715758,[8, 5, 10, 1, 12, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨18440939744011262,[8, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5311364314475581,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30596713644539845,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12906407008185487,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29140 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done)
def c29209 : Cut := ⟨29209,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-10878787173485114,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29209 : AnnotatedLeaf := [⟨⟨22232539456055437,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10949853471201861,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6073437003593569,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18638737858086314,[12, 0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨14163026248990753,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29209 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)
def c29230 : Cut := ⟨29230,[(0,4716158501352293),(127336279536511924,134410517288540364),(0,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f29230 : AnnotatedLeaf := [⟨⟨67058886614863,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10091881991529257,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20636591125305001,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13290770356907558,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27971291677571255,[0, 2, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t29230 : CornerProof.Search := (.branch (1,3) (.branch (2,2) (.branch (1,1) (.branch (2,1) .done .done) .done) .done) .done)
def c29318 : Cut := ⟨29318,[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(14148475504056880,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0)]⟩
def f29318 : AnnotatedLeaf := [⟨⟨5915370240332871,[0, 9, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24793681872427163,[0, 7, 8, 11, 4]⟩,.terminal⟩,⟨⟨6755503852509504,[0, 9, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24447032459233864,[0, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨10146005613424531,[2, 1, 3, 6, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t29318 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done))
def c29389 : Cut := ⟨29389,[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f29389 : AnnotatedLeaf := [⟨⟨1178908788845158,[0, 9, 8, 3, 1, 6, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4484301959653094,[0, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨54049933616056778,[0, 8, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨5224373515184971,[0, 9, 8, 5, 3, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7120076158187933,[0, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t29389 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)
def c29419 : Cut := ⟨29419,[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f29419 : AnnotatedLeaf := [⟨⟨12922584586549171,[0, 9, 7, 8, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨28793010466366618,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5181578859967863,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1521661324652316,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23638758800391966,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29419 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) .done .done))) .done)
def c29549 : Cut := ⟨29549,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f29549 : AnnotatedLeaf := [⟨⟨6037923490429570,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10980386147293176,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨34142010712485366,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12874481039362262,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8022792648357559,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29549 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)
def c29555 : Cut := ⟨29555,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f29555 : AnnotatedLeaf := [⟨⟨19675895975243364,[2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14226055256894566,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10646721955537798,[2, 10, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14144664186734702,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13364256663517503,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29555 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) .done)
def cuts : List Cut := [c29140,c29209,c29230,c29318,c29389,c29419,c29549,c29555]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29140,t29140,c29140.box),(f29209,t29209,c29209.box),(f29230,t29230,c29230.box),(f29318,t29318,c29318.box),(f29389,t29389,c29389.box),(f29419,t29419,c29419.box),(f29549,t29549,c29549.box),(f29555,t29555,c29555.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29140 : FifthStrict.CornerKernel.rawCheck f29140 t29140 c29140.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29140 : StrictCut c29140 := physical c29140 f29140 t29140 check29140
theorem check29209 : FifthStrict.CornerKernel.rawCheck f29209 t29209 c29209.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29209 : StrictCut c29209 := physical c29209 f29209 t29209 check29209
theorem check29230 : FifthStrict.CornerKernel.rawCheck f29230 t29230 c29230.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29230 : StrictCut c29230 := physical c29230 f29230 t29230 check29230
theorem check29318 : FifthStrict.CornerKernel.rawCheck f29318 t29318 c29318.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29318 : StrictCut c29318 := physical c29318 f29318 t29318 check29318
theorem check29389 : FifthStrict.CornerKernel.rawCheck f29389 t29389 c29389.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29389 : StrictCut c29389 := physical c29389 f29389 t29389 check29389
theorem check29419 : FifthStrict.CornerKernel.rawCheck f29419 t29419 c29419.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29419 : StrictCut c29419 := physical c29419 f29419 t29419 check29419
theorem check29549 : FifthStrict.CornerKernel.rawCheck f29549 t29549 c29549.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29549 : StrictCut c29549 := physical c29549 f29549 t29549 check29549
theorem check29555 : FifthStrict.CornerKernel.rawCheck f29555 t29555 c29555.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29555 : StrictCut c29555 := physical c29555 f29555 t29555 check29555
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29140
  · exact area29209
  · exact area29230
  · exact area29318
  · exact area29389
  · exact area29419
  · exact area29549
  · exact area29555
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0754
