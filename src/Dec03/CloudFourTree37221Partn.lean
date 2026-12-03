import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37221
def cn : Cut := ⟨37221,[(61310060517579817,61899580330248853),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2379734694199868,2549715743785573),(-1749085505280018,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨41319087663028957,[0, 2, 1, 11, 6, 12]⟩,.terminal⟩,⟨⟨30738506374898978,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37221
