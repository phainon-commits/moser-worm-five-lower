import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32700
def cn : Cut := ⟨32700,[(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨5908144233355936,[0, 7, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32510619471441663,[0, 7, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23187185553399761,[0, 9, 2, 8, 10, 1, 6]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10451644779730573,[2, 3, 1, 6, 0, 7]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree32700
