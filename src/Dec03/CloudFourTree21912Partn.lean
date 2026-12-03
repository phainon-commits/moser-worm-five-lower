import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21912
def cn00 : Cut := ⟨21912,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨4668310105469800,[0, 7, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨8782377192224430,[0, 7, 2, 1, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8367325089862943,[0, 7, 2, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨50239581650370761,[0, 7, 8, 1, 6]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨21912,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨39800668928586686,[9, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨21264052822153180,[9, 7, 8, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨4257412911784876,[0, 7, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6735459375403192,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done .done)))
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨21912,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨9472776061429371,[2, 10, 1, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨381644472349839,[0, 9, 7, 8, 10, 1, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4642351429249272,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6527973791297000,[0, 7, 8, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19411710929727548,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18294100743558219,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13327036610316684,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨21912,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (-2719696793371279) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (-2719696793371279) splitn01 arean010 arean011
def cn0 : Cut := ⟨21912,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-8159090380113836) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-8159090380113836) splitn0 arean00 arean01
def cn1 : Cut := ⟨21912,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21912,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree21912
