import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36535
def cn0 : Cut := ⟨36535,[(61310060517579817,66026219018932111),(91965090776369723,95502209652383943),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨34826697733986304,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27176777486238976,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨7563354924770560,[7, 0, 8, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2490763892932096,[4, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨36535,[(61310060517579817,66026219018932111),(91965090776369723,95502209652383943),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 3, 7, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (2,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done) .done) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36535,[(61310060517579817,66026219018932111),(91965090776369723,95502209652383943),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (14958332363542030) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (14958332363542030) splitn arean0 arean1
end FifthStrict.CloudFourTree36535
