import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14318
def cn : Cut := ⟨14318,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨12964895580746833,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24025805862143701,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨35066892595037401,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14318
