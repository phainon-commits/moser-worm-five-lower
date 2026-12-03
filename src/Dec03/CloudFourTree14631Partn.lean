import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14631
def cn : Cut := ⟨14631,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14631
