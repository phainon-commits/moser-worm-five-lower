import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15186
def cn0 : Cut := ⟨15186,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨8813828954145322,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨18977928013259995,[9, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨23251031898492194,[12, 0, 6, 2, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨9318428541412165,[6, 2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨11696376630618258,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15186,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨5086979138767638,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨422410912102375,[9, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨2074728150302151,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6642962579401774,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44063013866458502,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12130883790682659,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1636615600212833,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) .done) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) (.branch (1,0) (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15186,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-14958332363542032) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-14958332363542032) splitn arean0 arean1
end FifthStrict.CloudFourTree15186
