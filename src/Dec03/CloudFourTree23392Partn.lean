import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23392
def cn : Cut := ⟨23392,[(61899580330248853,62489100142917890),(208468943755088098,208579478719963542),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7309185132185309),(-8879972565267777,-8610882487532389),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨25092060838811768,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18553939818463368,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨10963968855618920,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9544436978766732,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4398650369855077,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨3504537176412071,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree23392
