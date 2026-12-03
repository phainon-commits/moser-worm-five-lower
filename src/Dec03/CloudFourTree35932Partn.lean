import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35932
def cn : Cut := ⟨35932,[(61310060517579817,61899580330248853),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-9149062643003164,-8879972565267777),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨294162949632285,[0, 8, 3, 11, 6, 12]⟩,.terminal⟩,⟨⟨2916108714152774,[0, 9, 8, 3, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨10648505792040573,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨12743341465674256,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26086245563873716,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨19369229552554329,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35932
