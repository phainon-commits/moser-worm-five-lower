import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21272
def cn00 : Cut := ⟨21272,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨2296040296416814,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨24383152705926453,[0, 9, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16283542330769210,[0, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8290467883524480,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20183111253680999,[0, 9, 8, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨621279567609977,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨21272,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨2296040296416814,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24383152705926453,[0, 9, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16283542330769210,[0, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8290467883524480,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20183111253680999,[0, 9, 8, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨621279567609977,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨21272,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (2152720621883097) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (2152720621883097) splitn0 arean00 arean01
def cn10 : Cut := ⟨21272,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨2296040296416814,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24383152705926453,[0, 9, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨16283542330769210,[0, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8290467883524480,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20183111253680999,[0, 9, 8, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨621279567609977,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21272,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨2296040296416814,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24383152705926453,[0, 9, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16283542330769210,[0, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8290467883524480,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20183111253680999,[0, 9, 8, 2, 5, 3, 10, 1, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨621279567609977,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21272,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (2152720621883097) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (2152720621883097) splitn1 arean10 arean11
def cn : Cut := ⟨21272,[(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree21272
