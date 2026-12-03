import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32521
def cn00 : Cut := ⟨32521,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨32521,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨9807528880874362,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18546388520244153,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17537071533562849,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨10835893716040744,[0, 9, 8, 3, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15330711387205826,[0, 8, 2, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨32521,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (3537118876014220) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (3537118876014220) splitn0 arean00 arean01
def cn1 : Cut := ⟨32521,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨9807528880874362,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18546388520244153,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17537071533562849,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10835893716040744,[0, 9, 8, 3, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15330711387205826,[0, 8, 2, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32521,[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree32521
