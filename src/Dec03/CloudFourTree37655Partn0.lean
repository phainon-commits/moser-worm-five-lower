import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37655
def cn0 : Cut := ⟨37655,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨19966791021602560,[1, 6, 12, 0, 9, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨679564554427136,[6, 12, 0, 9, 7, 2, 8, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4792404221677824,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12355142450666496,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4010793163228928,[9, 2, 10, 1, 3, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9986695685053184,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨8971388383174400,[10, 1, 6, 12, 0, 9, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11294814558097408,[9, 2, 8, 10, 3, 6, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
end FifthStrict.CloudFourTree37655
