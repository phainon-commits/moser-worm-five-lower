import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17800
def cn0 : Cut := ⟨17800,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-4079545190056918,-2039772595028459),(-4305441243766195,-757278475902497)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨18761075079516087,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6791199311098449,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25184986241336894,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15540934764729291,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5779398641247212,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨17800,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2039772595028459,0),(-4305441243766195,-2531359859834346)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨9181790716418864,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34050432371486570,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21011548036009928,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7813822914012571,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨17800,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2039772595028459,0),(-4305441243766195,-2531359859834346)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨18761075079516087,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6791199311098449,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25184986241336894,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15540934764729291,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5779398641247212,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨17800,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2039772595028459,0),(-4305441243766195,-2531359859834346)]⟩
theorem splitn10 : WormCoverage.split cn10.box 2 (7074237752028440) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 2 (7074237752028440) splitn10 arean100 arean101
def cn11 : Cut := ⟨17800,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2039772595028459,0),(-2531359859834346,-757278475902497)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨18761075079516087,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6791199311098449,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25184986241336894,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15540934764729291,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5779398641247212,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨17800,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-2039772595028459,0),(-4305441243766195,-757278475902497)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-2531359859834346) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-2531359859834346) splitn1 arean10 arean11
def cn : Cut := ⟨17800,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(3537118876014220,10611356628042660),(-10198862975142295,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-11839963420357035,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-757278475902497)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2039772595028459) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2039772595028459) splitn arean0 arean1
end FifthStrict.CloudFourTree17800
