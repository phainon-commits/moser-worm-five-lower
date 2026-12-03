import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35458
def cn00 : Cut := ⟨35458,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨9831661339189031,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8608256267851825,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16130671319969997,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨34101979730533962,[0, 6, 2, 1, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨3385025380383118,[5, 0, 6, 2, 1, 3]⟩,(.rotate 1 .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨35458,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨4896740960525036,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2426605772213738,[9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12409280959248289,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6862582301940994,[9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15234887355818168,[9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22700670839094872,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7526825849086836,[9, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done))
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨35458,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨24728333849200483,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22178226476894913,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9502946278349899,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15648087433482640,[0, 9, 2, 7, 10, 1, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done))
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨35458,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (-2719696793371279) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (-2719696793371279) splitn01 arean010 arean011
def cn0 : Cut := ⟨35458,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-13598483966856393) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-13598483966856393) splitn0 arean00 arean01
def cn1 : Cut := ⟨35458,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨816023933845076,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38682819440265168,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32558750663817690,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35458,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(0,14148475504056880),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree35458
