import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14833
def cn : Cut := ⟨14833,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨29919913227538479,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨15727732259827197,[0, 6, 7, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26409948550562258,[0, 6, 7, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14833
