import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21914
def cn000 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨33689690965673576,[9, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨3674619950615561,[9, 2, 10, 1, 5, 4, 12]⟩,.terminal⟩,⟨⟨11585206162951336,[9, 7, 8, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8319314971766277,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨14788761986921183,[0, 7, 8, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨3584196900728815,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4200045055125159,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12230045488529145,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10670955140609768,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11511056687997156,[0, 9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21007666735427128,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8853628029510760,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done)
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 7 (-2719696793371279) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 7 (-2719696793371279) splitn00 arean000 arean001
def cn010 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨33689690965673576,[9, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨3674619950615561,[9, 2, 10, 1, 5, 4, 12]⟩,.terminal⟩,⟨⟨11585206162951336,[9, 7, 8, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8319314971766277,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨14788761986921183,[0, 7, 8, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨3584196900728815,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4200045055125159,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12230045488529145,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10670955140609768,[0, 9, 7, 8, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11511056687997156,[0, 9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21007666735427128,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8853628029510760,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (-2719696793371279) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (-2719696793371279) splitn01 arean010 arean011
def cn0 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-2719696793371279) splitn0 arean00 arean01
def cn1 : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨30730441905147035,[0, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10561998715491507,[0, 9, 8, 1, 11, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9662202280142598,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21102951137146793,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21914,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree21914
