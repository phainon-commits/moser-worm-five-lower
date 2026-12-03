import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14543
def cn : Cut := ⟨14543,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2707614173295384,[8, 3, 11, 4, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨47171416756836856,[8, 1, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨22178563107795695,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14543
