import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28888
def cn : Cut := ⟨28888,[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17024737895686871,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨27238600565639199,[0, 5, 2, 6, 10, 1, 7, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44818993472288736,[5, 6, 10, 1, 11, 7, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree28888
