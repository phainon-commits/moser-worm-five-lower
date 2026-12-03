import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37226
def cn : Cut := ⟨37226,[(61310060517579817,61899580330248853),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨6520571445728127,[2, 10, 1, 11, 6, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨12599554932428594,[0, 9, 7, 8, 10, 1, 11, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨19730333790808126,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨33207133868963087,[8, 10, 3, 1, 6, 12, 0, 9, 7]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37226
