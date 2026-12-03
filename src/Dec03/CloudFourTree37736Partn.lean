import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37736
def cn : Cut := ⟨37736,[(61310060517579817,61899580330248853),(208468943755088098,208579478719963542),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8745427526400083,-8610882487532389),(2379734694199868,2549715743785573),(-1883630544147711,-1749085505280018)]⟩
def fn : AnnotatedLeaf := [⟨⟨18471885540185780,[0, 2, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14030831766703338,[0, 9, 7, 2, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11067269673014704,[0, 9, 2, 8, 10, 3, 1, 11, 4, 6, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10585812586827800,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9715882622195180,[0, 9, 8, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5067926025162568,[0, 9, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3117985823838566,[0, 9, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37736
