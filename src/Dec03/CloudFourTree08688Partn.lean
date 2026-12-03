import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08688
def cn0 : Cut := ⟨8688,[(16506554754733027,18864634005409174),(120262041784483484,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨8688,[(16506554754733027,18864634005409174),(120262041784483484,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨10165795438993513,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3552436864054055,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1824516367496438,[0, 2, 5, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨55895336039307958,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨619509328075968,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (2,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))) (.branch (1,3) .done .done))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨8688,[(16506554754733027,18864634005409174),(120262041784483484,141484755040568805),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree08688
