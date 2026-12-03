import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36570
def cn0 : Cut := ⟨36570,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨36570,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨26171325360334830,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18224386516241898,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17335382651155208,[9, 2, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨5032561743066374,[9, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5293937767129625,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done) .done)))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨36570,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨9864896761349182,[2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23318807542062012,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨5718814345562379,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10045399521204716,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2151423296960038,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20958252570789606,[2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,3) (.branch (2,0) .done .done) .done) .done) .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨36570,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (3537118876014220) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (3537118876014220) splitn1 arean10 arean11
def cn : Cut := ⟨36570,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-2152720621883098) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-2152720621883098) splitn arean0 arean1
end FifthStrict.CloudFourTree36570
