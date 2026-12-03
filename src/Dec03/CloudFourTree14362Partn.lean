import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14362
def cn : Cut := ⟨14362,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(7479166181771014,7819128280942424),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨11034088582459417,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨288393082199049,[0, 7, 8, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7460511821754484,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨53274600551514985,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14362
