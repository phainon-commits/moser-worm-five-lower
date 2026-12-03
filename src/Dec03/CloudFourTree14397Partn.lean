import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14397
def cn : Cut := ⟨14397,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7819128280942424),(-8879972565267777,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨13200295274269575,[2, 10, 1, 3, 6, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨20669941541520225,[8, 10, 1, 3, 6, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨27789032874331275,[2, 10, 1, 3, 6, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨10398324347806860,[8, 10, 1, 3, 6, 12, 0, 9, 7]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14397
