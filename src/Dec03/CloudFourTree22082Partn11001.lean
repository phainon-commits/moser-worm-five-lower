import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22082
def cn11001 : Cut := ⟨22082,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-10763603109415486,-10225422953944712),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn11001 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def tn11001 : CornerProof.Search := .done
theorem checkn11001 : CornerKernel.rawCheck fn11001 tn11001 cn11001.box = true := by decide +kernel
theorem arean11001 : StrictCut cn11001 := physical cn11001 fn11001 tn11001 checkn11001
end FifthStrict.CloudFourTree22082
