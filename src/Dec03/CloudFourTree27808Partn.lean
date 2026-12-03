import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27808
def cn : Cut := ⟨27808,[(4716158501352293,9432317002704587),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨15367827121799699,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15435163870243059,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23726986163857271,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17527616882027905,[0, 9, 8, 3, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree27808
