import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14811
def cn : Cut := ⟨14811,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨20206208934978776,[0, 6, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨6570652921256939,[0, 6, 7, 10, 3, 4, 12]⟩,.terminal⟩,⟨⟨32102383619753669,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨13178348561938550,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14811
