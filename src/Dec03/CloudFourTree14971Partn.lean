import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14971
def cn : Cut := ⟨14971,[(61887292611862537,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨14822433722770334,[2, 1, 11, 7, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨22910910326857979,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6360461928254620,[0, 9, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23758353317258632,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4205434742786369,[0, 9, 8, 5, 1, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14971
