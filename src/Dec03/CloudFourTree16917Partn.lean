import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16917
def cn00 : Cut := ⟨16917,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨25197825343421844,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨37180002452101481,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9679766242404610,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done (.branch (2,1) (.branch (2,0) .done .done) .done)) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨16917,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨22276575004693519,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32869626724162890,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8353826892692463,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8557565416379062,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨16917,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-2719696793371279) splitn0 arean00 arean01
def cn1 : Cut := ⟨16917,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (2,0) .done .done)) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨16917,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree16917
