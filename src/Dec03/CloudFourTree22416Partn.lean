import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22416
def cn : Cut := ⟨22416,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8499052479285243,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨29212213330695431,[0, 9, 2, 7, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13017111480712966,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16473604162708679,[0, 2, 7, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13354665063810858,[0, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22416
