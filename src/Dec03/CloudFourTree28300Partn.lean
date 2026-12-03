import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28300
def cn0 : Cut := ⟨28300,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(-10198862975142295,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3855616668952847,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5868865992654183,[0, 2, 1, 9, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38326410436151367,[0, 6, 2, 12, 1, 9, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1921720762895190,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14213066486842138,[2, 7, 1, 8, 4, 10, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11727530359385055,[0, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨28300,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(-10198862975142295,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3855616668952847,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨5868865992654183,[0, 2, 1, 9, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38326410436151367,[0, 6, 2, 12, 1, 9, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1921720762895190,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14213066486842138,[2, 7, 1, 8, 4, 10, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11727530359385055,[0, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨28300,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(-10198862975142295,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3855616668952847,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨5868865992654183,[0, 2, 1, 9, 5, 10]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38326410436151367,[0, 6, 2, 12, 1, 9, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1921720762895190,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14213066486842138,[2, 7, 1, 8, 4, 10, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11727530359385055,[0, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨28300,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(-10198862975142295,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3855616668952847,0),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (2152720621883097) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (2152720621883097) splitn1 arean10 arean11
def cn : Cut := ⟨28300,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(-10198862975142295,-9518938776799475),(0,538180155470774),(-13598483966856393,-10878787173485114),(-3855616668952847,0),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree28300
