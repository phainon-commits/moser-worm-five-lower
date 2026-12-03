import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14116
def cn0 : Cut := ⟨14116,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14962091428079005),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨1583137694872999,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14377807598963665,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4271951251957968,[4, 0, 9, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3795564590657577,[9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24991457053746371,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23037675847729353,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14116,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14962091428079005),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 0, 9, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14116,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14962091428079005),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 6 (12916323731298582) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (12916323731298582) splitn arean0 arean1
end FifthStrict.CloudFourTree14116
