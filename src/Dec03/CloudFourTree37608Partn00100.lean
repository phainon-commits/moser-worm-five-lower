import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37608
def cn00100 : Cut := ⟨37608,[(61310060517579817,63668139768255964),(84890853024341283,85775132743344838),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def fn00100 : AnnotatedLeaf := [⟨⟨16565850384905216,[3, 4, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨37927410072544768,[1, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨17564333580477952,[0, 5, 3, 4, 12]⟩,.terminal⟩]
def tn00100 : CornerProof.Search := .done
theorem checkn00100 : CornerKernel.rawCheck fn00100 tn00100 cn00100.box = true := by decide +kernel
theorem arean00100 : StrictCut cn00100 := physical cn00100 fn00100 tn00100 checkn00100
end FifthStrict.CloudFourTree37608
