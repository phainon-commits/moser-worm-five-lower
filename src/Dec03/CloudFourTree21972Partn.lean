import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21972
def cn0 : Cut := ⟨21972,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨18677800837597226,[0, 2, 9, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28629470929002280,[0, 11, 5, 9, 3, 7, 10]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13755529948484417,[0, 5, 6, 3, 7, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10994792322844010,[0, 11, 2, 9, 1, 7, 10]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21972,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨35859073498715755,[11, 5, 3, 4]⟩,.terminal⟩,⟨⟨35282788783114566,[0, 2, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨915731756097614,[0, 5, 3, 7, 10]⟩,.terminal⟩]
def tn10 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,1) .done .done) .done))) .done) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21972,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨2970965734035358,[11, 5, 9, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3967603757715397,[0, 5, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16903781602893021,[0, 5, 9, 3, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30840818893844024,[11, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨9464383873731351,[0, 2, 9, 6, 3, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7910040175708782,[0, 2, 9, 3, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,1) .done (.branch (0,2) (.branch (2,0) .done .done) .done)) .done)))) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21972,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
theorem splitn1 : WormCoverage.split cn1.box 0 (66026219018932111) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 0 (66026219018932111) splitn1 arean10 arean11
def cn : Cut := ⟨21972,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
theorem splitn : WormCoverage.split cn.box 2 (205152894808824767) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (205152894808824767) splitn arean0 arean1
end FifthStrict.CloudFourTree21972
