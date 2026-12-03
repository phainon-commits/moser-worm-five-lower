import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14615
def cn : Cut := ⟨14615,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨14083409222794085,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨11490883853313922,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11409220621784431,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨21825336854232592,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13248743485802904,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14615
