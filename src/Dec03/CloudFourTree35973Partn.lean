import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35973
def cn : Cut := ⟨35973,[(62489100142917890,63078619955586927),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7649147231356719,7819128280942424),(-9149062643003164,-8879972565267777),(2379734694199868,2549715743785573),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨19555322271694180,[8, 1, 3, 6, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨11138024167869348,[2, 1, 3, 6, 12, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨4772180402031223,[0, 9, 2, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨36592067196333184,[8, 1, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35973
