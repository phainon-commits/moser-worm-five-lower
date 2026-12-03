import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14365
def cn : Cut := ⟨14365,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7479166181771014,7819128280942424),(-9149062643003164,-8610882487532389),(3059658892542687,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨13550482512357649,[0, 2, 10, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12261141714833385,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨21254427729029564,[0, 9, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2195425915277645,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5637271882478833,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17158844283950858,[0, 9, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14365
