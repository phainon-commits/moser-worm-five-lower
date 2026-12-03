import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08398
def cn0 : Cut := ⟨8398,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9052859990355005),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨8398,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9052859990355005),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨34919371351615859,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17549889533752428,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨19588333152559647,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def tn1 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨8398,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9052859990355005),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-3229080932824647) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-3229080932824647) splitn arean0 arean1
end FifthStrict.CloudFourTree08398
