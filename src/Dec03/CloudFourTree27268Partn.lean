import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27268
def cn0 : Cut := ⟨27268,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨28692722869226882,[9, 0, 2, 1, 11, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30522096896383269,[9, 0, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨12842774272317783,[9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨27268,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨22860340667650131,[9, 0, 2, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2390675333810635,[9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24317857044187486,[9, 0, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨10232217985062487,[9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨12256503007217194,[9, 0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨27268,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-4305441243766195) splitn arean0 arean1
end FifthStrict.CloudFourTree27268
