import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35371
def cn0 : Cut := ⟨35371,[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(3988365492145159,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35371,[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(3988365492145159,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35371,[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,10878787173485113),(3988365492145159,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 5 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree35371
