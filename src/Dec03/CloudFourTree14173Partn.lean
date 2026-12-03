import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14173
def cn : Cut := ⟨14173,[(61310060517579817,61858469574247367),(84890853024341283,85775132743344838),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5099431487571146),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨15502324144115948,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨1698523664321121,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8251268111731815,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1760747486443099,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23503653645455777,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15608339095517032,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5732737890343140,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14173
