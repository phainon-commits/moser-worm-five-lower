import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35685
def cn1011011 : Cut := ⟨35685,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(7139204082599604,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def fn1011011 : AnnotatedLeaf := [⟨⟨18412496900703175,[0, 9, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨53645097137224760,[0, 9, 7, 2, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn1011011 : CornerProof.Search := .done
theorem checkn1011011 : CornerKernel.rawCheck fn1011011 tn1011011 cn1011011.box = true := by decide +kernel
theorem arean1011011 : StrictCut cn1011011 := physical cn1011011 fn1011011 tn1011011 checkn1011011
end FifthStrict.CloudFourTree35685
