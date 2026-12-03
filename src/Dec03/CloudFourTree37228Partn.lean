import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37228
def cn : Cut := ⟨37228,[(61310060517579817,61899580330248853),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6861796982252374),(6969223033013899,7139204082599604),(-8745427526400083,-8610882487532389),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨51538602398665716,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨642949159013348,[2, 8, 10, 3, 1, 11, 4, 12, 0, 9]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨19876042480248871,[2, 8, 10, 3, 1, 4, 12, 0, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37228
