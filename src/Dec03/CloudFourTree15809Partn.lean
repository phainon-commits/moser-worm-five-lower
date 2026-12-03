import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15809
def cn0 : Cut := ⟨15809,[(0,9432317002704587),(316572139403272702,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨16134418963374568,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨26178302022468874,[5, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29744873052084492,[0, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15809,[(0,9432317002704587),(316572139403272702,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨38478840531059712,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13957110407588352,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨424126780259584,[7, 1, 8, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2074894746623232,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨17122621572397056,[2, 7, 1, 4, 5]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15809,[(0,9432317002704587),(316572139403272702,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 4 (10763603109415485) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (10763603109415485) splitn arean0 arean1
end FifthStrict.CloudFourTree15809
