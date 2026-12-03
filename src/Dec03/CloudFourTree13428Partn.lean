import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree13428
def cn0000 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn0000 : AnnotatedLeaf := [⟨⟨10625459596870077,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1091274102341393,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32883451198485051,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11726685670372840,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15730723469858572,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn0000 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn0000 : CornerKernel.rawCheck fn0000 tn0000 cn0000.box = true := by decide +kernel
theorem arean0000 : StrictCut cn0000 := physical cn0000 fn0000 tn0000 checkn0000
def cn0001 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn0001 : AnnotatedLeaf := [⟨⟨9974417530872992,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1024409667943964,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30868619763646948,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11008169393826380,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14766872201677915,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4415105479959734,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn0001 : CornerProof.Search := .done
theorem checkn0001 : CornerKernel.rawCheck fn0001 tn0001 cn0001.box = true := by decide +kernel
theorem arean0001 : StrictCut cn0001 := physical cn0001 fn0001 tn0001 checkn0001
def cn000 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn000 : WormCoverage.split cn000.box 5 (-8159090380113836) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 5 (-8159090380113836) splitn000 arean0000 arean0001
def cn001 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨10788851032329373,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33389111612059900,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11907011047114810,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15972620346423850,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn001 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done .done)))) .done)
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (-8159090380113836) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (-8159090380113836) splitn00 arean000 arean001
def cn01 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨9974417530872992,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1024409667943964,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30868619763646948,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11008169393826380,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14766872201677915,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4415105479959734,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-5439393586742557) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-5439393586742557) splitn0 arean00 arean01
def cn10 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨10788851032329373,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33389111612059900,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11907011047114810,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15972620346423850,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,2) (.branch (2,1) .done .done) .done) .done))))) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨9974417530872992,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1024409667943964,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30868619763646948,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨11008169393826380,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14766872201677915,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4415105479959734,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-5439393586742557) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-5439393586742557) splitn1 arean10 arean11
def cn : Cut := ⟨13428,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree13428
