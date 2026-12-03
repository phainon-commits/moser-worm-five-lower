import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29465
def cn : Cut := ⟨29465,[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-61408922791002),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨19214012669074480,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36303027564057461,[2, 10, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15968972784990719,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨571581019805273,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree29465
