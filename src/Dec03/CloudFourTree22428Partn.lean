import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22428
def cn : Cut := ⟨22428,[(62489100142917890,63668139768255964),(311266461089251372,312150740808254927),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8499052479285243,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨16915342018888869,[0, 9, 7, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7617907304087031,[0, 9, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21100003714420270,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨2871061554739163,[0, 7, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨23553279445792601,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22428
