import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21766
def cn0 : Cut := ⟨21766,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4285263676283694)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨28905169478535742,[0, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378847979609454,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21685482150487615,[0, 2, 12, 1, 9, 8, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2076914551574231,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9011179877720891,[0, 6, 2, 12, 1, 9, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21766,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4285263676283694,8570527352567388)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨28905169478535742,[0, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10378847979609454,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21685482150487615,[0, 2, 12, 1, 9, 8, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2076914551574231,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9011179877720891,[0, 6, 2, 12, 1, 9, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21766,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4285263676283694,8570527352567388)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨28103427395352778,[0, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4017967199461724,[0, 6, 2, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10090970089587378,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21083992384199635,[0, 2, 12, 1, 9, 8, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8761236969326419,[0, 6, 2, 12, 1, 9, 3, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21766,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4285263676283694,8570527352567388)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (219301370312881648) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (219301370312881648) splitn1 arean10 arean11
def cn : Cut := ⟨21766,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8570527352567388)]⟩
theorem splitn : WormCoverage.split cn.box 8 (4285263676283694) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (4285263676283694) splitn arean0 arean1
end FifthStrict.CloudFourTree21766
