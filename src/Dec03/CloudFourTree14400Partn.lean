import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14400
def cn : Cut := ⟨14400,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨26815968521326415,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨13688043629910191,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨17491652586250975,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14061929300440352,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14400
