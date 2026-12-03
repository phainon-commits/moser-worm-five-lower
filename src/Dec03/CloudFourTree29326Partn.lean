import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29326
def cn0 : Cut := ⟨29326,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨371650516020698,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14906958289383140,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17116255075340304,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨36112103740179938,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3550626417003852,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,3) .done .done) .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨29326,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨371650516020698,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14906958289383140,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17116255075340304,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨36112103740179938,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3550626417003852,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨29326,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree29326
