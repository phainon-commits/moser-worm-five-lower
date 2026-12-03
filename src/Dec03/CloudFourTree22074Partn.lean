import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22074
def cn : Cut := ⟨22074,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,6189958033024885),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(7819128280942424,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨27934770106637957,[0, 9, 6, 2, 3, 11, 4, 5, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7005805633175442,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37117018298114535,[0, 9, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,3) (.branch (2,0) .done .done) .done) .done))) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22074
