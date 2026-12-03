import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19880
def cn0 : Cut := ⟨19880,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,11552322475324553),(13598483966856391,16318180760227669),(9339411424565633,12916323731298582),(0,2719696793371278),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 8, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨19880,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,11552322475324553),(13598483966856391,16318180760227669),(9339411424565633,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨28198983110236075,[0, 6, 3, 11, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43858610927691860,[0, 9, 6, 3, 8, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨19880,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,11552322475324553),(13598483966856391,16318180760227669),(9339411424565633,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 8 (2152720621883097) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (2152720621883097) splitn arean0 arean1
end FifthStrict.CloudFourTree19880
