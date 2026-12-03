import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37608
def cn0011 : Cut := ⟨37608,[(61310060517579817,63668139768255964),(84890853024341283,85775132743344838),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn0011 : AnnotatedLeaf := [⟨⟨22977789334483743,[0, 9, 8, 2, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17273746614436926,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9016543189652494,[0, 9, 2, 5, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7076533822986109,[0, 9, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5979178806613000,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5407316438636066,[0, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4107998872098002,[0, 9, 2, 5, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨218486959021596,[0, 9, 5, 3, 7, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn0011 : CornerProof.Search := .done
theorem checkn0011 : CornerKernel.rawCheck fn0011 tn0011 cn0011.box = true := by decide +kernel
theorem arean0011 : StrictCut cn0011 := physical cn0011 fn0011 tn0011 checkn0011
end FifthStrict.CloudFourTree37608
