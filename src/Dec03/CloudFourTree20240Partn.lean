import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20240
def cn : Cut := ⟨20240,[(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree20240
