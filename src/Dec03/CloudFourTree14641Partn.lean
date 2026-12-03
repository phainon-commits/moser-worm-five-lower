import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14641
def cn : Cut := ⟨14641,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8839014578456653,9518938776799473),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4372264358000424,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨9162403818308908,[0, 6, 7, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨20658787839266629,[2, 10, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨37864138022351972,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14641
