import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22082
def cn1100010 : Cut := ⟨22082,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7819128280942424,8159090380113834),(-10763603109415486,-10225422953944712),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn1100010 : AnnotatedLeaf := [⟨⟨15617535373898529,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7327291021321222,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28505385114567460,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20607382528140724,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1100010 : CornerProof.Search := .done
theorem checkn1100010 : CornerKernel.rawCheck fn1100010 tn1100010 cn1100010.box = true := by decide +kernel
theorem arean1100010 : StrictCut cn1100010 := physical cn1100010 fn1100010 tn1100010 checkn1100010
end FifthStrict.CloudFourTree22082
