import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14582
def cn : Cut := ⟨14582,[(61310060517579817,62489100142917890),(311266461089251372,312150740808254927),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(7819128280942424,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨128864198297728,[0, 9, 7, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2398125872861375,[0, 7, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨13512988280048736,[0, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5504964339992408,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨3184844703787167,[0, 7, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨31349705444769740,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15978101198170779,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14582
