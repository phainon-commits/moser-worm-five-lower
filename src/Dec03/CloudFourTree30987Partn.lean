import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30987
def cn0 : Cut := ⟨30987,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-5439393586742557),(-17221764975064777,-10531569730278013),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨30987,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-5439393586742557),(-10531569730278013,-3841374485491249),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨19061845206412655,[9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32685082325915362,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2527636860123188,[9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17783029645476729,[9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨30987,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-5439393586742557),(-17221764975064777,-3841374485491249),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-10531569730278013) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-10531569730278013) splitn arean0 arean1
end FifthStrict.CloudFourTree30987
