import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30739
def cn0 : Cut := ⟨30739,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨8827003955812213,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨21229604803402615,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 8 true (.side 5 true) (.cut 0 5 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6370085429741082,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14553198866775326,[0, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨40920642922090,[0, 9, 2, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 8 true (.side 5 true) (.cut 0 5 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21036780339274608,[0, 9, 8, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 8 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal)) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨30739,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨8827003955812213,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21229604803402615,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6370085429741082,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14553198866775326,[0, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨40920642922090,[0, 9, 2, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨21036780339274608,[0, 9, 8, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 10 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨30739,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-679924198342820,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 8 (2152720621883097) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (2152720621883097) splitn arean0 arean1
end FifthStrict.CloudFourTree30739
