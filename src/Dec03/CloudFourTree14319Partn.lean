import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14319
def cn : Cut := ⟨14319,[(61310060517579817,61899580330248853),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7479166181771014),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨5589593096296599,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2264466743819114,[0, 9, 8, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3836413964823670,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22797631586892271,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨37569488646096279,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14319
