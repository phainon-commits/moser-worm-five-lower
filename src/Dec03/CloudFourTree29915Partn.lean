import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29915
def cn00 : Cut := ⟨29915,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨568341446722417,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16017311265908923,[2, 10, 1, 8, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12090633559443693,[0, 9, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27144936370037093,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16236371395815807,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨29915,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨29915,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-8159090380113836) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-8159090380113836) splitn0 arean00 arean01
def cn1 : Cut := ⟨29915,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨568341446722417,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16017311265908923,[2, 10, 1, 8, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12090633559443693,[0, 9, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27144936370037093,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16236371395815807,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨29915,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree29915
