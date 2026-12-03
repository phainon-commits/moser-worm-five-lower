import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23363
def cn : Cut := ⟨23363,[(61310060517579817,61899580330248853),(208468943755088098,208579478719963542),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(6799241983428195,7139204082599604),(-8879972565267777,-8610882487532389),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨42747918711231797,[0, 9, 2, 8, 10, 3, 1, 11, 4, 6, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24091236518110132,[0, 7, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3024013520904270,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨2194425287681737,[0, 2, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree23363
