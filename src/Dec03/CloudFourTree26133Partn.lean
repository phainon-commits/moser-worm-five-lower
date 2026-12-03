import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree26133
def cn : Cut := ⟨26133,[(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨4615861949226079,[4, 0, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4843357218942012,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4843357218942012,[5, 6, 10, 1, 11, 12, 4, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36852142150299126,[4, 0, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15831885530014083,[4, 0, 9, 2, 10, 1, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5070989970504620,[5, 10, 1, 11, 12, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) (.branch (2,0) (.branch (0,0) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree26133
