import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19492
def cn0 : Cut := ⟨19492,[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,4305441243766194),(0,5439393586742556),(8610882487532388,15573195309868043),(0,2719696793371278),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 4, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨19492,[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,15573195309868043),(0,2719696793371278),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 4, 6]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨19492,[(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,15573195309868043),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 4 (4305441243766194) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (4305441243766194) splitn arean0 arean1
end FifthStrict.CloudFourTree19492
