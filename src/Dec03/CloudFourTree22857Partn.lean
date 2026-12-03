import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22857
def cn0 : Cut := ⟨22857,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-7534522176590841,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨11308773355911096,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25473303158659046,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1274846484541128,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨13395685434484017,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13598619218960400,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨885791537544479,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6120574847827766,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨22857,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-7534522176590841,-6996342021120067),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2305705307151487,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨15743409902619623,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44241337416492128,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9767141411664695,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨22857,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-12238635570170754) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-12238635570170754) splitn arean0 arean1
end FifthStrict.CloudFourTree22857
