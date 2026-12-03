import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22429
def cn : Cut := ⟨22429,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2279812926223245,[0, 2, 3, 5, 12]⟩,.terminal⟩,⟨⟨3541915810348087,[0, 2, 3, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15571887408050547,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨50663977893306054,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22429
