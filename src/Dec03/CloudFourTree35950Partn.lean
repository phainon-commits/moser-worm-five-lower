import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35950
def cn : Cut := ⟨35950,[(61310060517579817,61899580330248853),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7819128280942424),(-9149062643003164,-8879972565267777),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨10823899102666572,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨42632103127189570,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨18601591808071792,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree35950
