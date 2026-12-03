import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18027
def cn : Cut := ⟨18027,[(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨32138043675255816,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9478443884495396,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13372560087187677,[9, 8, 5, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3439687759342258,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13628858631646786,[0, 2, 5, 10, 1, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (1,1) (.branch (1,0) (.branch (2,3) .done (.branch (2,0) (.branch (2,2) (.branch (0,0) .done .done) .done) .done)) .done) .done))))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree18027
