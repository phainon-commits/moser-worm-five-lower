import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15377
def cn0 : Cut := ⟨15377,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2039772595028459),(-3229080932824647,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5499923839231861,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10888336173789425,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21126613770164938,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨488604170484709,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13503211145401700,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3910809687509355,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨16640095251345945,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨15377,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-3229080932824647,-1614540466412324)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨5499923839231861,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10888336173789425,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21126613770164938,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨488604170484709,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13503211145401700,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3910809687509355,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16640095251345945,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨15377,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-1614540466412324,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨5499923839231861,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10888336173789425,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21126613770164938,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨488604170484709,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13503211145401700,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3910809687509355,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨16640095251345945,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done)))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨15377,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2039772595028459,0),(-3229080932824647,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-1614540466412324) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-1614540466412324) splitn1 arean10 arean11
def cn : Cut := ⟨15377,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2039772595028459) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2039772595028459) splitn arean0 arean1
end FifthStrict.CloudFourTree15377
