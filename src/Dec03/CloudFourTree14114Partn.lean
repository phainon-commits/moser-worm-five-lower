import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14114
def cn0 : Cut := ⟨14114,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨9807577837403349,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3345750611656304,[9, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1604596231809308,[7, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨580369733245162,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨18165609082893175,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨34525798788286800,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4027891752633834,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14114,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨34043538966200955,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨28918491012956524,[7, 0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨9095564058770455,[9, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14114,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 8 (2152720621883097) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (2152720621883097) splitn arean0 arean1
end FifthStrict.CloudFourTree14114
