import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21980
def cn0 : Cut := ⟨21980,[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨563261890182640,[12, 3, 5, 0, 11]⟩,.terminal⟩,⟨⟨514900868338010,[2, 3, 5, 0, 11]⟩,.terminal⟩,⟨⟨18748937463454619,[2, 8, 1, 5, 0, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨38225507682917801,[0, 6, 7, 1, 5, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2495598826339228,[0, 6, 12, 1, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9422325062183802,[12, 1, 5, 0, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨2087062244511833,[0, 6, 12, 3, 4, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,0) .done .done)) (.branch (2,3) (.branch (0,3) .done .done) (.branch (0,0) .done .done))))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21980,[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 2, 9, 3, 5, 0]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21980,[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583)]⟩
theorem splitn : WormCoverage.split cn.box 2 (205152894808824767) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (205152894808824767) splitn arean0 arean1
end FifthStrict.CloudFourTree21980
