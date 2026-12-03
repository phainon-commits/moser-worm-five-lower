import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree34098
def cn0 : Cut := ⟨34098,[(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-16642192055274856,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 8]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨34098,[(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-16642192055274856,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨34098,[(61310060517579817,66026219018932111),(0,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-16642192055274856,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-16318180760227671) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-16318180760227671) splitn arean0 arean1
end FifthStrict.CloudFourTree34098
