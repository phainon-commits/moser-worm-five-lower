import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35361
def cn0 : Cut := ⟨35361,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨17381720485437184,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨31407723046405632,[9, 8, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨23268150506085120,[4, 0, 9, 8, 3, 1]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35361,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35361,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 8 (2152720621883097) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (2152720621883097) splitn arean0 arean1
end FifthStrict.CloudFourTree35361
