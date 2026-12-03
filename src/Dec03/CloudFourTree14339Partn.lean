import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14339
def cn : Cut := ⟨14339,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(7819128280942424,8159090380113834),(-9687242798473938,-9418152720738551),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 10, 1, 6, 12, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14339
