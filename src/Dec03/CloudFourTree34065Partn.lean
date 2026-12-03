import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree34065
def cn0 : Cut := ⟨34065,[(56593902016227524,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11221788526865054),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨34039381026852185,[0, 9, 5, 2, 1, 11, 7, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨38018213011075750,[0, 5, 2, 6, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨34065,[(56593902016227524,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-11221788526865054,-9527253322431525),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨34039381026852185,[0, 9, 5, 2, 1, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨38018213011075750,[0, 5, 2, 6, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨34065,[(56593902016227524,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9527253322431525),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-11221788526865054) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-11221788526865054) splitn arean0 arean1
end FifthStrict.CloudFourTree34065
