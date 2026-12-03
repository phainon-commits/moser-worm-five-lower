import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14938
def cn : Cut := ⟨14938,[(61858469574247367,61887292611862537),(85730010373451121,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨30760775846393994,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5991577054750691,[0, 9, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10936116771762441,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24369124365020809,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14938
