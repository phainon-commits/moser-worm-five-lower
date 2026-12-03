import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27786
def cn00 : Cut := ⟨27786,[(16506554754733027,18864634005409174),(113187804032455044,123799160660497704),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12913763524982415),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨23304924637764289,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14401087317927092,[2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7637168219297868,[4, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11718237103209514,[2, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9889691851515227,[9, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5106484908213944,[9, 8, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨27786,[(16506554754733027,18864634005409174),(123799160660497704,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12913763524982415),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨23304924637764289,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14401087317927092,[2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7637168219297868,[4, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11718237103209514,[2, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9889691851515227,[9, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5106484908213944,[9, 8, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨27786,[(16506554754733027,18864634005409174),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12913763524982415),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 1 (123799160660497704) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 1 (123799160660497704) splitn0 arean00 arean01
def cn1 : Cut := ⟨27786,[(16506554754733027,18864634005409174),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12913763524982415),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨23304924637764289,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14401087317927092,[2, 5, 10, 1, 4, 7, 12]⟩,(.cut 3 5 true (.side 4 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7637168219297868,[4, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11718237103209514,[2, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9889691851515227,[9, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5106484908213944,[9, 8, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨27786,[(16506554754733027,18864634005409174),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-13598483966856393),(8610882487532388,12913763524982415),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-16318180760227671) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-16318180760227671) splitn arean0 arean1
end FifthStrict.CloudFourTree27786
