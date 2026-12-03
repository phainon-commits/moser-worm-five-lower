import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35425
def cn0 : Cut := ⟨35425,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨23831791174510356,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3754131906431333,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9422960907815918,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5527042930920817,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨29521667118249510,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35425,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨1083912594231157,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨13529963666579821,[4, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3788348451171894,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨22004546468326313,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2570219436864870,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5834104544633920,[2, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21492001739195799,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1754497136924158,[0, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) (.branch (0,0) (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done .done)) (.branch (1,3) .done (.branch (1,1) (.branch (2,3) (.branch (1,2) (.branch (2,2) (.branch (0,2) (.branch (0,1) .done .done) .done) .done) .done) .done) .done))) (.branch (1,0) (.branch (2,0) .done .done) (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (1,2) (.branch (2,3) .done .done) .done)) .done) (.branch (1,2) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)))))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35425,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-2152720621883098) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-2152720621883098) splitn arean0 arean1
end FifthStrict.CloudFourTree35425
