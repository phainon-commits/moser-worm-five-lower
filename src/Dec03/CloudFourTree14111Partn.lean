import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14111
def cn0 : Cut := ⟨14111,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 12, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14111,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨20510995119821454,[0, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21229471734256032,[0, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7838399138711947,[0, 5, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22478728045138501,[2, 3, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14111,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree14111
