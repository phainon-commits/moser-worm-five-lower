import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29348
def cn : Cut := ⟨29348,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(0,8159090380113834),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def fn : AnnotatedLeaf := [⟨⟨29414338795647390,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4295527015813771,[0, 9, 2, 3, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨14643339386401351,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8313050290523601,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15391338549541821,[0, 9, 2, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree29348
