import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree12915
def cn0 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2039772595028459),(-3229080932824647,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5184575375012934,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨238843037707995,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3929028653599282,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3143655715200303,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1586104304433436,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨25253253508617580,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1095293802967690,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31626839640388712,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 7 true (.side 12 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-3229080932824647,-1614540466412324)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-3229080932824647,-1614540466412324)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨5184575375012934,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨238843037707995,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3929028653599282,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3143655715200303,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1586104304433436,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨25253253508617580,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1095293802967690,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31626839640388712,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-3229080932824647,-1614540466412324)]⟩
theorem splitn10 : WormCoverage.split cn10.box 2 (3537118876014220) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 2 (3537118876014220) splitn10 arean100 arean101
def cn1100 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,-1019886297514230),(-1614540466412324,0)]⟩
def fn1100 : AnnotatedLeaf := [⟨⟨5184575375012934,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨238843037707995,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3929028653599282,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3143655715200303,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1586104304433436,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨25253253508617580,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1095293802967690,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31626839640388712,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn1100 : CornerProof.Search := .done
theorem checkn1100 : CornerKernel.rawCheck fn1100 tn1100 cn1100.box = true := by decide +kernel
theorem arean1100 : StrictCut cn1100 := physical cn1100 fn1100 tn1100 checkn1100
def cn11010 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-1019886297514230,0),(-1614540466412324,-807270233206162)]⟩
def fn11010 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def tn11010 : CornerProof.Search := .done
theorem checkn11010 : CornerKernel.rawCheck fn11010 tn11010 cn11010.box = true := by decide +kernel
theorem arean11010 : StrictCut cn11010 := physical cn11010 fn11010 tn11010 checkn11010
def cn11011 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-1019886297514230,0),(-807270233206162,0)]⟩
def fn11011 : AnnotatedLeaf := [⟨⟨5184575375012934,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨238843037707995,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨3929028653599282,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3143655715200303,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1586104304433436,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨25253253508617580,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1095293802967690,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31626839640388712,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn11011 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn11011 : CornerKernel.rawCheck fn11011 tn11011 cn11011.box = true := by decide +kernel
theorem arean11011 : StrictCut cn11011 := physical cn11011 fn11011 tn11011 checkn11011
def cn1101 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-1019886297514230,0),(-1614540466412324,0)]⟩
theorem splitn1101 : WormCoverage.split cn1101.box 8 (-807270233206162) = some (cn11010.box,cn11011.box) := by decide +kernel
theorem arean1101 : StrictCut cn1101 :=
  CloudFourSplit.join cn1101 cn11010 cn11011 8 (-807270233206162) splitn1101 arean11010 arean11011
def cn110 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-1614540466412324,0)]⟩
theorem splitn110 : WormCoverage.split cn110.box 7 (-1019886297514230) = some (cn1100.box,cn1101.box) := by decide +kernel
theorem arean110 : StrictCut cn110 :=
  CloudFourSplit.join cn110 cn1100 cn1101 7 (-1019886297514230) splitn110 arean1100 arean1101
def cn111 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-1614540466412324,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨5184575375012934,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨238843037707995,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3929028653599282,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3143655715200303,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1586104304433436,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨25253253508617580,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1095293802967690,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31626839640388712,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def tn111 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-1614540466412324,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 2 (3537118876014220) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 2 (3537118876014220) splitn11 arean110 arean111
def cn1 : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-3229080932824647,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-1614540466412324) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-1614540466412324) splitn1 arean10 arean11
def cn : Cut := ⟨12915,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2039772595028459) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2039772595028459) splitn arean0 arean1
end FifthStrict.CloudFourTree12915
