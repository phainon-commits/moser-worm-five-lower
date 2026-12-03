import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree29880
def cn0 : Cut := ⟨29880,[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-1733885856537640),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-11839963420357035,-8610882487532389)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨26040789137625045,[0, 6, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46016804900302890,[11, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨29880,[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-1733885856537640),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-11839963420357035,-8610882487532389)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26040789137625045,[0, 6, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 7 true (.side 6 true) (.cut 4 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨46016804900302890,[11, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) (.branch (0,1) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨29880,[(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,-1733885856537640),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-11839963420357035,-8610882487532389)]⟩
theorem splitn : WormCoverage.split cn.box 5 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree29880
