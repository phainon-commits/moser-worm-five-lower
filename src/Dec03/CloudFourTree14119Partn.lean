import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14119
def cn0 : Cut := ⟨14119,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨3538887006417088,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11777916848138472,[2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17203660487359086,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7526094601096445,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19694574849514593,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12316460245402248,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨14119,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨7647102727730283,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2361182448801288,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4979112230055206,[2, 1, 5, 12, 9]⟩,.terminal⟩,⟨⟨5262278398497933,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10971655865372323,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7429687024176939,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9790988223893201,[9, 2, 7, 10, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨6668371449510872,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16947215669889888,[9, 2, 10, 1, 11, 4, 12]⟩,.terminal⟩]
def tn100 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,1) (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done) (.branch (2,1) (.branch (0,0) (.branch (2,3) (.branch (0,1) .done .done) .done) (.branch (0,1) .done .done)) .done)) .done))
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨14119,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨10833260731559864,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12066197219905969,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12530855642156241,[2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4583918110993877,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3590179976112416,[9, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨25558281132594570,[9, 2, 10, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨2894901224604995,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def tn101 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,1) (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done) (.branch (2,1) (.branch (0,0) (.branch (2,3) .done .done) (.branch (0,1) .done .done)) (.branch (0,0) (.branch (1,0) .done .done) .done))) .done))
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨14119,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
theorem splitn10 : WormCoverage.split cn10.box 5 (-9518938776799475) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 5 (-9518938776799475) splitn10 arean100 arean101
def cn11 : Cut := ⟨14119,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨4983877542864123,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨765137653569026,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12272642899475373,[2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21603820230712699,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19321581848153949,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨13110533863152764,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (0,3) .done (.branch (2,0) (.branch (0,1) .done .done) (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) (.branch (0,0) (.branch (2,3) .done .done) .done)))) .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨14119,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
theorem splitn1 : WormCoverage.split cn1.box 3 (-6799241983428197) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 3 (-6799241983428197) splitn1 arean10 arean11
def cn : Cut := ⟨14119,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-2152720621883098) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-2152720621883098) splitn arean0 arean1
end FifthStrict.CloudFourTree14119
