import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37220
def cn : Cut := ⟨37220,[(61310060517579817,61899580330248853),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2379734694199868,2549715743785573),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4284971338624681,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨21010845391065257,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨434656379210769,[8, 3, 1, 11, 6, 12, 0, 9, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨12493395374035831,[8, 10, 1, 6, 12, 0, 9, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨24757934964716075,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨9075790590275319,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37220
