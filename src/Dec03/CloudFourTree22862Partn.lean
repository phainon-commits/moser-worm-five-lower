import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22862
def cn0 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨15850902379135552,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21976119315161213,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24523289112983469,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9707283230647700,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨23807726916270771,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨18046025614357572,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨30203841507299592,[6, 2, 7, 10, 1, 8, 4, 0]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨6267365960448448,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10182303030971765,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5820622496745312,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8237528593808698,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨41549773955953710,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn110 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done) .done)
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn1110 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1110 : AnnotatedLeaf := [⟨⟨9987856550403586,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11264288156621929,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7665207694970263,[6, 2, 10, 1, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨17213105580603351,[0, 9, 6, 2, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20637468354453941,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5289667700874863,[0, 9, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def tn1110 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
theorem checkn1110 : CornerKernel.rawCheck fn1110 tn1110 cn1110.box = true := by decide +kernel
theorem arean1110 : StrictCut cn1110 := physical cn1110 fn1110 tn1110 checkn1110
def cn1111 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1111 : AnnotatedLeaf := [⟨⟨18351633237726257,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10492553569525424,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨3384872621668783,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39828534609007470,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def tn1111 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,3) (.branch (1,0) .done (.branch (0,3) (.branch (1,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done)) (.branch (0,3) .done .done)) .done) .done)
theorem checkn1111 : CornerKernel.rawCheck fn1111 tn1111 cn1111.box = true := by decide +kernel
theorem arean1111 : StrictCut cn1111 := physical cn1111 fn1111 tn1111 checkn1111
def cn111 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn111 : WormCoverage.split cn111.box 5 (-12238635570170754) = some (cn1110.box,cn1111.box) := by decide +kernel
theorem arean111 : StrictCut cn111 :=
  CloudFourSplit.join cn111 cn1110 cn1111 5 (-12238635570170754) splitn111 arean1110 arean1111
def cn11 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 3 (-12238635570170754) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 3 (-12238635570170754) splitn11 arean110 arean111
def cn1 : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 2 (3537118876014220) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 2 (3537118876014220) splitn1 arean10 arean11
def cn : Cut := ⟨22862,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-2152720621883098) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-2152720621883098) splitn arean0 arean1
end FifthStrict.CloudFourTree22862
