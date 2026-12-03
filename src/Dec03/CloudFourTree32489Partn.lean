import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32489
def cn00 : Cut := ⟨32489,[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,8842797190035550),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨29120556466134529,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7949840665517864,[0, 9, 3, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9233263380863966,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨736483048991836,[0, 9, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25017450476419738,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨32489,[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,8842797190035550),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨5687916553642074,[0, 9, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨26821904986211230,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7322314435646587,[0, 9, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8504429281844366,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨678348244718014,[0, 9, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23042680535865663,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨32489,[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,8842797190035550),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (-1359848396685640) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (-1359848396685640) splitn0 arean00 arean01
def cn1 : Cut := ⟨32489,[(0,4716158501352293),(120262041784483484,123799160660497704),(8842797190035550,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨5687916553642074,[0, 9, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨26821904986211230,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7322314435646587,[0, 9, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8504429281844366,[0, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨678348244718014,[0, 9, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23042680535865663,[0, 9, 2, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32489,[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (8842797190035550) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (8842797190035550) splitn arean0 arean1
end FifthStrict.CloudFourTree32489
