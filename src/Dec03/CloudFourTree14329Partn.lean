import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14329
def cn : Cut := ⟨14329,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨10367356526303474,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7863174557154819,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨8894750713113826,[0, 9, 8, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18170355714619626,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26761956526736188,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14329
