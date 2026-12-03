import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35477
def cn00 : Cut := ⟨35477,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨34379077493060653,[9, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨8860435958944678,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨12889526245541343,[9, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11066852100671404,[0, 7, 8, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4861702239709855,[9, 2, 10, 1, 3, 4, 12]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨35477,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨12656114116166137,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7877359534764109,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2851592385444180,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13123197998428127,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14083413142070985,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3465896489713935,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18000020371340458,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (2,3) (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done)) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35477,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (-2719696793371279) splitn0 arean00 arean01
def cn10 : Cut := ⟨35477,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 8, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨35477,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done) .done)))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35477,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (-2719696793371279) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (-2719696793371279) splitn1 arean10 arean11
def cn : Cut := ⟨35477,[(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,7074237752028440),(0,2719696793371278),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35477
