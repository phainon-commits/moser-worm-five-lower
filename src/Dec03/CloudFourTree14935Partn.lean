import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14935
def cn : Cut := ⟨14935,[(61858469574247367,61887292611862537),(85730010373451121,86659412462348393),(3537118876014220,4421398595017775),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨5181175198507641,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23404298617183649,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨13761235266363088,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29710884955873556,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14935
