import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35446
def cn00 : Cut := ⟨35446,[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,0),(-3399620991714099,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨17548483632150016,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨40231423198615552,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨14277687207162368,[0, 8, 10, 1, 3, 4]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨35446,[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,0),(-3399620991714099,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨15976969056631040,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨17068303924095232,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15042422312883968,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨14370380518780416,[0, 7, 8, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9599518225537280,[1, 3, 6, 0, 7, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35446,[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-3399620991714099,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (2719696793371278) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (2719696793371278) splitn0 arean00 arean01
def cn1 : Cut := ⟨35446,[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-3399620991714099,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35446,[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-3399620991714099,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree35446
