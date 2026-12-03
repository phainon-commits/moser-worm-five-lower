import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22017
def cn : Cut := ⟨22017,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8499052479285243,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨10403570933281109,[0, 9, 2, 7, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14569876524841133,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25764054804262090,[7, 1, 11, 4, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨21320091775543603,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22017
