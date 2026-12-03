import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36663
def cn : Cut := ⟨36663,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(8499052479285243,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨16701706855447270,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨21858044732882422,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨23122170271145681,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨10375672178452561,[0, 9, 6, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36663
