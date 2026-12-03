import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35476
def cn0 : Cut := ⟨35476,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨1219823379011184,[9, 2, 1, 6]⟩,.terminal⟩,⟨⟨10504632450403447,[0, 7, 8, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7122519775319391,[0, 2, 1, 11, 3, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14152081074896443,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39058537358297468,[0, 7, 2, 1, 6]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨35476,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 3, 4, 12]⟩,.terminal⟩]
def tn10 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨35476,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨4325312570799346,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24319379789584075,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7916330731616989,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6582917850921053,[0, 9, 7, 8, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2606966004755231,[0, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26306687090251239,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,1) (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35476,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (-2719696793371279) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (-2719696793371279) splitn1 arean10 arean11
def cn : Cut := ⟨35476,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-8159090380113836) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-8159090380113836) splitn arean0 arean1
end FifthStrict.CloudFourTree35476
