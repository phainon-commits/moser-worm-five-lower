import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15181
def cn0 : Cut := ⟨15181,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5935006222938583,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨12204891179026775,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨13905122968614566,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨14845084234822622,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨25167489432525387,[9, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (2,1) (.branch (0,1) .done .done) .done))))) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15181,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4880399018773174,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨2657865901309589,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨48712761454627244,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9239864290747800,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨777454530175523,[2, 7, 1, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5789248842294602,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15181,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree15181
