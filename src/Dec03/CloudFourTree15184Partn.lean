import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15184
def cn0 : Cut := ⟨15184,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-42775549548735)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨2742766894050882,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13608778965822999,[6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨5613187995152754,[6, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨23272785054053143,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21828536643750241,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4991538485097914,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15184,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-42775549548735)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨18469197940587710,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53588396097340225,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15184,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-42775549548735)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-1359848396685640) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-1359848396685640) splitn arean0 arean1
end FifthStrict.CloudFourTree15184
