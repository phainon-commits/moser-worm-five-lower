import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22064
def cn : Cut := ⟨22064,[(61310060517579817,62489100142917890),(313035020527258482,313919300246262037),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(7819128280942424,8159090380113834),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨4381718170223012,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨67675875867704923,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22064
