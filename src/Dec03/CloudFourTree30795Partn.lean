import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30795
def cn00 : Cut := ⟨30795,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587855042205688,-4293927521102844),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-7116400781426360,-3558200390713180)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 10, 1, 6, 0, 7]⟩,(.rotate 1 .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨30795,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587855042205688,-4293927521102844),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-3558200390713180,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨30795,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587855042205688,-4293927521102844),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-7116400781426360,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-3558200390713180) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-3558200390713180) splitn0 arean00 arean01
def cn1 : Cut := ⟨30795,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-4293927521102844,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-7116400781426360,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨30795,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587855042205688,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-7116400781426360,0)]⟩
theorem splitn : WormCoverage.split cn.box 4 (-4293927521102844) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (-4293927521102844) splitn arean0 arean1
end FifthStrict.CloudFourTree30795
