import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14959
def cn : Cut := ⟨14959,[(61887292611862537,63668139768255964),(84890853024341283,85775132743344838),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2491469131079981,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5887580136553073,[0, 5, 10, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1318082191249225,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32621664516274440,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13016773360448194,[0, 5, 1, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3705743279068339,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨1875445085944487,[0, 5, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨11140836337310193,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14959
