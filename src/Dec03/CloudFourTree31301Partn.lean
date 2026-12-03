import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree31301
def cn0 : Cut := ⟨31301,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-4370845039570659),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨35143792422403976,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15967721301749615,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20946080313774343,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨31301,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4370845039570659),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨31301,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4370845039570659),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨35143792422403976,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15967721301749615,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20946080313774343,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨31301,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-4370845039570659),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-2152720621883098) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-2152720621883098) splitn1 arean10 arean11
def cn : Cut := ⟨31301,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(0,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-6458161865649292,-4370845039570659),(-2719696793371279,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree31301
