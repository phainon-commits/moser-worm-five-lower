import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27774
def cn00 : Cut := ⟨27774,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨32815172944463616,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17672454024833797,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14240708298531312,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7329258770099210,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) (.branch (2,0) .done .done) .done) .done) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨27774,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨27774,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (8610882487532388) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (8610882487532388) splitn0 arean00 arean01
def cn10 : Cut := ⟨27774,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨32815172944463616,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17672454024833797,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14240708298531312,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7329258770099210,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨27774,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨36530870144157719,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19673524933188599,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15853198960581616,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) (.branch (0,1) .done .done) .done) .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨27774,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (8610882487532388) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (8610882487532388) splitn1 arean10 arean11
def cn : Cut := ⟨27774,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree27774
