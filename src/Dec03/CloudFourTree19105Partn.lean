import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19105
def cn00 : Cut := ⟨19105,[(0,4716158501352293),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨28999663057553010,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1268527880343198,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3340734033057513,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38448669066974213,[0, 9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨19105,[(0,4716158501352293),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨27255133310476029,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1192217179151142,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3139765839524541,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4334761271276967,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 7 true (.side 9 true) (.cut 3 7 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨36135716437499254,[0, 9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨19105,[(0,4716158501352293),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 4 (4305441243766194) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 4 (4305441243766194) splitn0 arean00 arean01
def cn1 : Cut := ⟨19105,[(0,4716158501352293),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨27713665242332674,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3192588288770141,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4407687954012803,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36743652552812316,[0, 9, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨19105,[(0,4716158501352293),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree19105
