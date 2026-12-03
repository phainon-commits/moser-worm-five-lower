import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35971
def cn : Cut := ⟨35971,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7819128280942424),(-9149062643003164,-8879972565267777),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨1916255124251540,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13437575972662778,[2, 10, 1, 3, 6, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨10166396255212602,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨14410273436187829,[0, 9, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22083029892374713,[0, 9, 7, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10044063357238471,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35971
