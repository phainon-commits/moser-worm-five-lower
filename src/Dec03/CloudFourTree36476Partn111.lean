import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36476
def cn111 : Cut := ⟨36476,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6727251943384680,-6458161865649292),(8159090380113834,8499052479285243),(-11301783264886261,-10763603109415486),(2549715743785573,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨12064122273560447,[0, 6, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19880169002486641,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨23292193141761698,[0, 9, 6, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16821109620119149,[0, 9, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
end FifthStrict.CloudFourTree36476
