import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35574
def cn0 : Cut := ⟨35574,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨58190406077925012,[9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13867187960002923,[9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨35574,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨10750935755422523,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1744170206333280,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4773028164398107,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27580461719354829,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨6729055263462126,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8977859501096834,[0, 6, 2, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11502083427860234,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨35574,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨9836477544327477,[2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12188782355780409,[2, 10, 1, 3, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨700848661502770,[2, 10, 1, 11, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨25945241586509529,[2, 10, 1, 11, 3, 4, 12, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨10537234260340163,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12849009629467586,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (0,0) (.branch (2,3) (.branch (2,1) .done .done) .done) (.branch (2,3) .done .done)) .done) .done)
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨35574,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
theorem splitn10 : WormCoverage.split cn10.box 2 (3537118876014220) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 2 (3537118876014220) splitn10 arean100 arean101
def cn11 : Cut := ⟨35574,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨51992342006678333,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20065252031249602,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35574,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (2152720621883097) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (2152720621883097) splitn1 arean10 arean11
def cn : Cut := ⟨35574,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-2152720621883098) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-2152720621883098) splitn arean0 arean1
end FifthStrict.CloudFourTree35574
