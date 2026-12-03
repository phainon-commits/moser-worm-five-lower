import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37229
def cn : Cut := ⟨37229,[(61310060517579817,61899580330248853),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8745427526400083,-8610882487532389),(2549715743785573,2719696793371278),(-1749085505280018,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨825245432384486,[0, 2, 10, 1, 11, 6, 12]⟩,.terminal⟩,⟨⟨16796128837533268,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨12879138770183280,[2, 10, 1, 11, 4, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨33941857270274937,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨7615223727551963,[0, 7, 8, 1, 11, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37229
