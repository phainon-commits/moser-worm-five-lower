import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree31170
def cn : Cut := ⟨31170,[(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,4843621399236968),(-2039772595028460,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨226467440163111,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35949576270048355,[0, 2, 7, 3, 1, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨425137994817486,[9, 7, 3, 1, 4, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35456412332898982,[0, 7, 1, 5, 4]⟩,.terminal⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree31170
