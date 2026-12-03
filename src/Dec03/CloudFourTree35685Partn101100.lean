import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35685
def cn101100 : Cut := ⟨35685,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(15638256561884849,15978218661056259),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn101100 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn101100 : CornerProof.Search := .done
theorem checkn101100 : CornerKernel.rawCheck fn101100 tn101100 cn101100.box = true := by decide +kernel
theorem arean101100 : StrictCut cn101100 := physical cn101100 fn101100 tn101100 checkn101100
end FifthStrict.CloudFourTree35685
