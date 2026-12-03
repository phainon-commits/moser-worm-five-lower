import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14332
def cn : Cut := ⟨14332,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨23753675266196095,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨36733576781808628,[8, 10, 3, 6, 12, 0, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨11570341989923211,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14332
