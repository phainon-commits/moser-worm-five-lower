import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22082
def cn1101 : Cut := ⟨22082,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn1101 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 3, 4, 5, 12, 0, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def tn1101 : CornerProof.Search := .done
theorem checkn1101 : CornerKernel.rawCheck fn1101 tn1101 cn1101.box = true := by decide +kernel
theorem arean1101 : StrictCut cn1101 := physical cn1101 fn1101 tn1101 checkn1101
end FifthStrict.CloudFourTree22082
