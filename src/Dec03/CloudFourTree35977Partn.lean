import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35977
def cn : Cut := ⟨35977,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨25661962863821637,[0, 8, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨15469075128371261,[0, 9, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4782560663522917,[0, 2, 10, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨26143995382212120,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35977
