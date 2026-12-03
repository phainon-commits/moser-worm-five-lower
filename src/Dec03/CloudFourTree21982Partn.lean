import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21982
def cn0 : Cut := ⟨21982,[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨3646067925286187,[0, 2, 9, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6204227085207149,[0, 2, 9, 8, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3898779888357505,[0, 2, 9, 8, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22746885913779820,[0, 11, 2, 9, 3, 5, 10]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35561633225297273,[0, 6, 7, 3, 5, 10]⟩,(.rotate 1 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21982,[(56593902016227524,66026219018932111),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨20386848768765019,[0, 2, 9, 1, 5, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4124843372011372,[2, 9, 8, 1, 5, 10, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3606965659315689,[0, 6, 7, 1, 4, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨13388706669890150,[0, 6, 7, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨30550229567945703,[2, 9, 3, 1, 4, 11]⟩,(.rotate 5 .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done)))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21982,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨2499446490683116,[2, 7, 9, 3, 5, 0, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7008113572862997,[0, 6, 2, 9, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12440879667826681,[0, 6, 2, 9, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12690639359462431,[2, 7, 8, 3, 5, 0, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19866760761427606,[2, 7, 3, 5, 0, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17551754185665102,[2, 7, 1, 5, 11]⟩,.terminal⟩]
def tn11 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21982,[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
theorem splitn1 : WormCoverage.split cn1.box 0 (66026219018932111) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 0 (66026219018932111) splitn1 arean10 arean11
def cn : Cut := ⟨21982,[(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
theorem splitn : WormCoverage.split cn.box 2 (205152894808824767) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (205152894808824767) splitn arean0 arean1
end FifthStrict.CloudFourTree21982
