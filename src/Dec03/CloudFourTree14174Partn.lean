import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14174
def cn : Cut := ⟨14174,[(61310060517579817,61858469574247367),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5099431487571146),(-9687242798473938,-9149062643003164),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨9546042916537667,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8620799918315016,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨3928834029966814,[0, 9, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19321220479319849,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13962795416924327,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10874314486565585,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5803586790298675,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14174
