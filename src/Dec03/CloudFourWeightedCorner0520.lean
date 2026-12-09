import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0520
def c10163 : Cut := ⟨10163,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10163 : AnnotatedLeaf := [⟨⟨21237446636418586,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38242757876810425,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3487721722675810,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9089667802023113,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10163 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)
def c10164 : Cut := ⟨10164,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10164 : AnnotatedLeaf := [⟨⟨11903887657583118,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17015517261838589,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15457615721664740,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27680573396841487,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10164 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)
def c10222 : Cut := ⟨10222,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-11734205210163508,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10222 : AnnotatedLeaf := [⟨⟨2500287256190904,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10989328062367719,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34921453383737991,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23646525335631320,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t10222 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def c10250 : Cut := ⟨10250,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f10250 : AnnotatedLeaf := [⟨⟨34418878831036396,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14163894542998910,[0, 9, 6, 7, 10, 11, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17816459325078745,[0, 6, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5658361338813883,[0, 9, 6, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t10250 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c10256 : Cut := ⟨10256,[(66026219018932111,70742377520284405),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f10256 : AnnotatedLeaf := [⟨⟨34418878831036396,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14163894542998910,[0, 9, 6, 7, 10, 11, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17816459325078745,[0, 6, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5658361338813883,[0, 9, 6, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t10256 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c10267 : Cut := ⟨10267,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-12248921971863652,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10267 : AnnotatedLeaf := [⟨⟨2500287256190904,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10989328062367719,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34921453383737991,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23646525335631320,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t10267 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def c10580 : Cut := ⟨10580,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-5439393586742557,0),(-8499117556299861,-4305441243766195)]⟩
def f10580 : AnnotatedLeaf := [⟨⟨18863720166610673,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19924821200089678,[4, 7, 0, 12, 2, 5, 1, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6854672316815996,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26414380354411587,[8, 1, 11, 6, 4, 7, 0, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t10580 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)
def c10629 : Cut := ⟨10629,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10629 : AnnotatedLeaf := [⟨⟨24412501667537355,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16898206634053713,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7180084490403545,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23566801245933321,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t10629 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def cuts : List Cut := [c10163,c10164,c10222,c10250,c10256,c10267,c10580,c10629]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10163,t10163,c10163.box),(f10164,t10164,c10164.box),(f10222,t10222,c10222.box),(f10250,t10250,c10250.box),(f10256,t10256,c10256.box),(f10267,t10267,c10267.box),(f10580,t10580,c10580.box),(f10629,t10629,c10629.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10163 : FifthStrict.CornerKernel.rawCheck f10163 t10163 c10163.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10163 : StrictCut c10163 := physical c10163 f10163 t10163 check10163
theorem check10164 : FifthStrict.CornerKernel.rawCheck f10164 t10164 c10164.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10164 : StrictCut c10164 := physical c10164 f10164 t10164 check10164
theorem check10222 : FifthStrict.CornerKernel.rawCheck f10222 t10222 c10222.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10222 : StrictCut c10222 := physical c10222 f10222 t10222 check10222
theorem check10250 : FifthStrict.CornerKernel.rawCheck f10250 t10250 c10250.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10250 : StrictCut c10250 := physical c10250 f10250 t10250 check10250
theorem check10256 : FifthStrict.CornerKernel.rawCheck f10256 t10256 c10256.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10256 : StrictCut c10256 := physical c10256 f10256 t10256 check10256
theorem check10267 : FifthStrict.CornerKernel.rawCheck f10267 t10267 c10267.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10267 : StrictCut c10267 := physical c10267 f10267 t10267 check10267
theorem check10580 : FifthStrict.CornerKernel.rawCheck f10580 t10580 c10580.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10580 : StrictCut c10580 := physical c10580 f10580 t10580 check10580
theorem check10629 : FifthStrict.CornerKernel.rawCheck f10629 t10629 c10629.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10629 : StrictCut c10629 := physical c10629 f10629 t10629 check10629
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10163
  · exact area10164
  · exact area10222
  · exact area10250
  · exact area10256
  · exact area10267
  · exact area10580
  · exact area10629
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0520
