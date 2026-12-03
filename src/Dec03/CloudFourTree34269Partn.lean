import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree34269
def cn0 : Cut := ⟨34269,[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 3 6 true (.side 1 true) .terminal (.cut 0 2 true (.side 10 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨34269,[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨34269,[(56593902016227524,75458536021636699),(81353734148327062,84890853024341283),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]⟩
theorem splitn : WormCoverage.split cn.box 4 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (-4305441243766195) splitn arean0 arean1
end FifthStrict.CloudFourTree34269
