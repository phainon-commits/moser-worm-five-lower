import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35926
def cn : Cut := ⟨35926,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(6799241983428195,7139204082599604),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨25628958056560741,[2, 10, 3, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨15215695593064004,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨3043339078436056,[2, 10, 1, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨3544400709392169,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19815216411520824,[8, 10, 1, 11, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4809984188954139,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35926
