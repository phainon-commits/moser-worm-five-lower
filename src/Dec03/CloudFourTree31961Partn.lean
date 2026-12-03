import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree31961
def cn00 : Cut := ⟨31961,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨31961,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨4016422923272348,[0, 2, 3, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11922589244853329,[0, 2, 3, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7004930025195495,[2, 3, 1, 11, 8, 5, 0]⟩,.terminal⟩,⟨⟨49113651844606762,[0, 9, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done)))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨31961,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
theorem splitn0 : WormCoverage.split cn0.box 4 (2152720621883097) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 4 (2152720621883097) splitn0 arean00 arean01
def cn1 : Cut := ⟨31961,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3578810736105471,[0, 2, 3, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10623555140177506,[0, 2, 3, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨6241702942829582,[2, 3, 1, 11, 8, 5, 0]⟩,.terminal⟩,⟨⟨7851085886948640,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43762439331866733,[0, 9, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨31961,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree31961
