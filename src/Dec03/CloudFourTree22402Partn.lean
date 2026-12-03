import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22402
def cn : Cut := ⟨22402,[(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8159090380113834,8499052479285243),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨13259976917674190,[0, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10381745202853750,[0, 6, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨33713034129009448,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14702837788390546,[0, 9, 7, 10, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22402
