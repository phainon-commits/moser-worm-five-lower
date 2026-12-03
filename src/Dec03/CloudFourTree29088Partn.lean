import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29088
def cn : Cut := ⟨29088,[(63668139768255964,64257659580925000),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-9687242798473938),(2634706268578425,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree29088
