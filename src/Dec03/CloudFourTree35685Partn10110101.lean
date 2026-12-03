import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35685
def cn10110101 : Cut := ⟨35685,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,7139204082599604),(-9149062643003164,-8610882487532389),(3059658892542687,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn10110101 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn10110101 : CornerProof.Search := .done
theorem checkn10110101 : CornerKernel.rawCheck fn10110101 tn10110101 cn10110101.box = true := by decide +kernel
theorem arean10110101 : StrictCut cn10110101 := physical cn10110101 fn10110101 tn10110101 checkn10110101
end FifthStrict.CloudFourTree35685
