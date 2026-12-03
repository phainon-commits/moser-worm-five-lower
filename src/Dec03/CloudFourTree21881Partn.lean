import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21881
def cn0 : Cut := ⟨21881,[(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 10, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21881,[(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 10, 3, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21881,[(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (19037877553598947) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (19037877553598947) splitn arean0 arean1
end FifthStrict.CloudFourTree21881
