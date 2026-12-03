import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36949
def cn0 : Cut := ⟨36949,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨36949,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26142118976319377,[2, 7, 10, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31910119259111293,[2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10001970697508433,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4003385104988831,[0, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36949,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree36949
