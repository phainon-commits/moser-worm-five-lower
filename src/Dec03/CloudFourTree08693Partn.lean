import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08693
def cn : Cut := ⟨8693,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨13374741271172378,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17941654587352344,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40741198179403213,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree08693
