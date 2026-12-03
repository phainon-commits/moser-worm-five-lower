import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36476
def cn0 : Cut := ⟨36476,[(61310060517579817,63668139768255964),(312150740808254927,313035020527258482),(3537118876014220,4421398595017775),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,8499052479285243),(-11301783264886261,-10763603109415486),(2549715743785573,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨13788520234633520,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10251736585847511,[2, 10, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨7593688811170570,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40423648406276333,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,1) (.branch (1,1) (.branch (2,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
end FifthStrict.CloudFourTree36476
