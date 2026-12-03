import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20990
def cn0 : Cut := ⟨20990,[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨391537949263191,[0, 5, 10, 1, 4, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29221125733861278,[0, 5, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15057038362144753,[0, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27387891992658712,[0, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨20990,[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨303803968082150,[0, 5, 10, 1, 4, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22673393387487614,[0, 5, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11683128061003978,[0, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16146326585127675,[0, 10, 1, 6, 7, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21250942036226515,[0, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨20990,[(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (12916323731298582) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (12916323731298582) splitn arean0 arean1
end FifthStrict.CloudFourTree20990
