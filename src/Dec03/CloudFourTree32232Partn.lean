import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32232
def cn0 : Cut := ⟨32232,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-4305441243766195,-751932523000824),(16318180760227669,21757574346970226),(-10757644666964490,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨32232,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-751932523000824),(16318180760227669,21757574346970226),(-10757644666964490,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨35113919001240514,[0, 5, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36943675036687421,[0, 2, 9, 3, 7, 4]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32232,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-4305441243766195,-751932523000824),(16318180760227669,21757574346970226),(-10757644666964490,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
theorem splitn : WormCoverage.split cn.box 2 (205152894808824767) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (205152894808824767) splitn arean0 arean1
end FifthStrict.CloudFourTree32232
