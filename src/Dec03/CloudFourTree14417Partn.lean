import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14417
def cn : Cut := ⟨14417,[(61310060517579817,61899580330248853),(207805733965835432,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7479166181771014),(-9149062643003164,-8879972565267777),(2719696793371278,3059658892542687),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨49468096681333727,[0, 2, 10, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨3994379202770782,[0, 9, 7, 8, 10, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨4982744437197876,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨13612373716625548,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14417
