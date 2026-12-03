import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22016
def cn : Cut := ⟨22016,[(61310060517579817,62489100142917890),(311266461089251372,312150740808254927),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8159090380113834,8499052479285243),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨30287600503829497,[0, 9, 7, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨18522350576311441,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨19222860206133414,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨4024782751653581,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22016
