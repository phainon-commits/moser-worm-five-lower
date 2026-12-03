import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14416
def cn : Cut := ⟨14416,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨9744066912729088,[0, 2, 10, 1, 11, 6, 12]⟩,.terminal⟩,⟨⟨5865431373303232,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9630028132059099,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨46818067619836515,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 8 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14416
