import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17574
def cn0 : Cut := ⟨17574,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21345665757563696,-18831923258895684),(-14349070814288558,-12916323731298583),(-16318180760227671,-11291212415840895),(-15668660092753251,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨3108520435491065,[2, 7, 1, 11, 4, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20251578629970470,[0, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24812358191995477,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23885136780470921,[0, 9, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨17574,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-18831923258895684,-16318180760227671),(-14349070814288558,-12916323731298583),(-16318180760227671,-11291212415840895),(-15668660092753251,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3108520435491065,[2, 7, 1, 11, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20251578629970470,[0, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24812358191995477,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23885136780470921,[0, 9, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨17574,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21345665757563696,-16318180760227671),(-14349070814288558,-12916323731298583),(-16318180760227671,-11291212415840895),(-15668660092753251,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-18831923258895684) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-18831923258895684) splitn arean0 arean1
end FifthStrict.CloudFourTree17574
