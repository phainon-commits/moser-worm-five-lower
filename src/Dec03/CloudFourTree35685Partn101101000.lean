import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35685
def cn101101000 : Cut := ⟨35685,[(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,7139204082599604),(-9149062643003164,-8610882487532389),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn101101000 : AnnotatedLeaf := [⟨⟨19226312504690084,[0, 9, 7, 8, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32255276896190502,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨18648469398924794,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1927535238122554,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn101101000 : CornerProof.Search := .done
theorem checkn101101000 : CornerKernel.rawCheck fn101101000 tn101101000 cn101101000.box = true := by decide +kernel
theorem arean101101000 : StrictCut cn101101000 := physical cn101101000 fn101101000 tn101101000 checkn101101000
end FifthStrict.CloudFourTree35685
