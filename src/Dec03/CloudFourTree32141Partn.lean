import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32141
def cn00 : Cut := ⟨32141,[(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨24790263604281192,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47267330433646743,[0, 5, 1, 11, 6, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨32141,[(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨24790263604281192,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨47267330433646743,[0, 5, 1, 11, 6, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨32141,[(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 4 (10763603109415485) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 4 (10763603109415485) splitn0 arean00 arean01
def cn1 : Cut := ⟨32141,[(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨24790263604281192,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47267330433646743,[0, 5, 1, 11, 6, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32141,[(0,9432317002704587),(81353734148327062,84890853024341283),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (15069044353181679) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (15069044353181679) splitn arean0 arean1
end FifthStrict.CloudFourTree32141
