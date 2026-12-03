import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35938
def cn : Cut := ⟨35938,[(61899580330248853,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨12287527188157441,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨9288152894758783,[0, 7, 8, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11653955100029031,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨11784158488711954,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨27043800366270724,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35938
