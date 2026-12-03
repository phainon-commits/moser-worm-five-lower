import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree25776
def cn0 : Cut := ⟨25776,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,-88996172668423)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨14730581028228478,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4954292130949738,[0, 2, 7, 10, 1, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27500953891472716,[2, 7, 1, 4, 9, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨24871766987277003,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) .done .done)))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨25776,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,-88996172668423)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨14730581028228478,[4, 6, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨4954292130949738,[0, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27500953891472716,[2, 7, 1, 4, 9, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨24871766987277003,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) .done .done)))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨25776,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,-88996172668423)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree25776
