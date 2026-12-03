import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22461
def cn : Cut := ⟨22461,[(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(8159090380113834,8499052479285243),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨5479728689696415,[0, 7, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨3634971271977128,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9808339260191970,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5694276789237425,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨9644980731340316,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6085170573976329,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31710126721508350,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22461
