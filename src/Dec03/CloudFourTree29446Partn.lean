import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29446
def cn0 : Cut := ⟨29446,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨13898989498267652,[0, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13423178144798060,[0, 2, 8, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17674863919008801,[0, 2, 5, 12, 1, 9, 4, 10]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27060562475853421,[0, 2, 12, 1, 9, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨29446,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨13898989498267652,[0, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13423178144798060,[0, 2, 8, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17674863919008801,[0, 2, 5, 12, 1, 9, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27060562475853421,[0, 2, 12, 1, 9, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨29446,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 4 (4305441243766194) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (4305441243766194) splitn arean0 arean1
end FifthStrict.CloudFourTree29446
