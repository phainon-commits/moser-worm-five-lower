import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36109
def cn : Cut := ⟨36109,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨9005559665251812,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14397645501345516,[2, 10, 1, 11, 6, 12, 0, 9]⟩,(.rotate 7 .terminal)⟩,⟨⟨20837825689073199,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7005599051058935,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20810964131198472,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree36109
