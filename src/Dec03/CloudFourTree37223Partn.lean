import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37223
def cn : Cut := ⟨37223,[(61310060517579817,61899580330248853),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8745427526400083,-8610882487532389),(2379734694199868,2549715743785573),(-1749085505280018,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨20057038834623565,[2, 1, 11, 6, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨28814161416622394,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨23186393786681975,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37223
