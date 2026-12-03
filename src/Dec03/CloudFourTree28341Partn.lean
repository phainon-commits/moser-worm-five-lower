import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28341
def cn : Cut := ⟨28341,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨3333019810800198,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨8261759264998306,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9654129478762493,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31328421938112239,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19480263545254698,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree28341
