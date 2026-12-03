import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree12866
def cn0 : Cut := ⟨12866,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨12866,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3709830901326646,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7352276350887803,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6255487134478961,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17172695500079900,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12776542532050274,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16584273258635352,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8206488360468997,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨12866,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree12866
