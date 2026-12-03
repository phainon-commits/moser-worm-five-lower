import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35580
def cn0 : Cut := ⟨35580,[(60131020892241743,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨27279397425778936,[9, 7, 8, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16572653450609305,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨14031385167191585,[9, 2, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨14174157994348108,[0, 7, 2, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35580,[(60131020892241743,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4833627875635036,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨20278722005068617,[0, 9, 7, 8, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4866552431502846,[0, 2, 10, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1841090406758696,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12183017015492652,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28054584303470086,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35580,[(60131020892241743,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35580
