import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21969
def cn0 : Cut := ⟨21969,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5317680960537904,[0, 9, 8, 2, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨903480163671316,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9893528774282558,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨35874007795368085,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20068896344068070,[0, 9, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done))) (.branch (1,3) .done (.branch (1,1) .done .done))) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21969,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨6806428186001635,[0, 9, 8, 2, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20371623215302362,[0, 9, 8, 5, 3, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21382856576726972,[0, 5, 3, 1, 7]⟩,.terminal⟩,⟨⟨6322739495868128,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨3096613785864040,[0, 8, 5, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14077332778164797,[0, 9, 8, 2, 11, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21969,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨21053018106782271,[0, 9, 5, 2, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264509814230023,[0, 8, 5, 2, 11, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27738355372694185,[0, 8, 5, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7001710744221455,[0, 8, 5, 2, 10, 1, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21969,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 0 (66026219018932111) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 0 (66026219018932111) splitn1 arean10 arean11
def cn : Cut := ⟨21969,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree21969
