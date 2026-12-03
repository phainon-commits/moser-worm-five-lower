import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22466
def cn : Cut := ⟨22466,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(8499052479285243,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨5826148022991951,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨14875573244011950,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨51355872770924033,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22466
