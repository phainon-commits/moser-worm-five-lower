import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21587
def cn00 : Cut := ⟨21587,[(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨34279751575957191,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22358379995950526,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3436005702640419,[0, 2, 3, 1, 8, 4, 5, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5183408196472691,[5, 0, 2, 1, 11, 8]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6800048566907107,[9, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
end FifthStrict.CloudFourTree21587
