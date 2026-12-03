import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14249
def cn111110 : Cut := ⟨14249,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn111110 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn111110 : CornerProof.Search := .done
theorem checkn111110 : CornerKernel.rawCheck fn111110 tn111110 cn111110.box = true := by decide +kernel
theorem arean111110 : StrictCut cn111110 := physical cn111110 fn111110 tn111110 checkn111110
end FifthStrict.CloudFourTree14249
