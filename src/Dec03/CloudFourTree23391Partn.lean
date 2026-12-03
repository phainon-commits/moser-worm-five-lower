import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23391
def cn : Cut := ⟨23391,[(61899580330248853,62489100142917890),(208358408790212653,208468943755088098),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-8879972565267777,-8610882487532389),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨27620043845760377,[12, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25485479549068044,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9073980067675516,[0, 9, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8118089023344435,[0, 9, 2, 8, 10, 3, 1, 11, 6, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1760001552079564,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree23391
