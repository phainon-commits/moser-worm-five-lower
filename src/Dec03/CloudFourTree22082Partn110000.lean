import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22082
def cn110000 : Cut := ⟨22082,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-10763603109415486,-10225422953944712),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn110000 : AnnotatedLeaf := [⟨⟨36866156197597358,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5191331644329693,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17650407427477141,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3363434334520995,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8986264434002746,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn110000 : CornerProof.Search := .done
theorem checkn110000 : CornerKernel.rawCheck fn110000 tn110000 cn110000.box = true := by decide +kernel
theorem arean110000 : StrictCut cn110000 := physical cn110000 fn110000 tn110000 checkn110000
end FifthStrict.CloudFourTree22082
