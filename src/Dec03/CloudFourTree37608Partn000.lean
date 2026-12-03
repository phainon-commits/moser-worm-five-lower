import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37608
def cn000 : Cut := ⟨37608,[(61310060517579817,63668139768255964),(84890853024341283,85775132743344838),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨23172944276023592,[0, 9, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18454576819815160,[0, 8, 5, 10, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15603796151478974,[0, 5, 10, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9521592230174992,[0, 2, 5, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5304684560435218,[0, 8, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
end FifthStrict.CloudFourTree37608
