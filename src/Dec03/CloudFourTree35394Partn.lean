import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35394
def cn00 : Cut := ⟨35394,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨41284281868780287,[4, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11973066130366733,[4, 0, 2, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2805031362203696,[4, 9, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15995214676577219,[4, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨35394,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨1600497235568362,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36588623096099576,[9, 2, 5, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15452956565144798,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4191142915833623,[9, 2, 5, 1, 6, 4, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14224374225281574,[2, 5, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35394,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (-19037877553598949) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (-19037877553598949) splitn0 arean00 arean01
def cn1 : Cut := ⟨35394,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨10516012722414019,[2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34939649618496880,[4, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨26601931697017035,[4, 0, 2, 10, 1, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35394,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-13598483966856393) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-13598483966856393) splitn arean0 arean1
end FifthStrict.CloudFourTree35394
