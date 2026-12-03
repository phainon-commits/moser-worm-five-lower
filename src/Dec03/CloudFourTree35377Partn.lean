import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35377
def cn0000 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn0000 : AnnotatedLeaf := [⟨⟨8005767960902188,[4, 12, 0, 2, 6, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16911143494199313,[4, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17887808088564122,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29252874494262311,[2, 6, 10, 1, 11, 7, 8, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn0000 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
theorem checkn0000 : CornerKernel.rawCheck fn0000 tn0000 cn0000.box = true := by decide +kernel
theorem arean0000 : StrictCut cn0000 := physical cn0000 fn0000 tn0000 checkn0000
def cn0001 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn0001 : AnnotatedLeaf := [⟨⟨1796180583332152,[4, 12, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16414784845732211,[6, 1, 4, 8, 0]⟩,.terminal⟩,⟨⟨4100037901426942,[4, 12, 2, 10, 1]⟩,.terminal⟩,⟨⟨7057954650729413,[8, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8922851157175984,[4, 12, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨33765784899531230,[8, 12, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn0001 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
theorem checkn0001 : CornerKernel.rawCheck fn0001 tn0001 cn0001.box = true := by decide +kernel
theorem arean0001 : StrictCut cn0001 := physical cn0001 fn0001 tn0001 checkn0001
def cn000 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn000 : WormCoverage.split cn000.box 4 (10763603109415485) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 4 (10763603109415485) splitn000 arean0000 arean0001
def cn001 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨3636962799761148,[2, 6, 1, 11, 4, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33595375030699806,[2, 10, 1, 11, 7, 4, 8, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨34825256207466981,[2, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn00 : WormCoverage.split cn00.box 1 (445676978377791737) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 1 (445676978377791737) splitn00 arean000 arean001
def cn01 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨6196878723824755,[4, 12, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9958565436645401,[9, 5, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31554680981173188,[2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12763208693842577,[4, 12, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11584260202442013,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) .done .done))) (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) (.branch (0,0) (.branch (1,0) .done .done) (.branch (1,0) (.branch (0,3) (.branch (1,2) .done .done) .done) (.branch (0,3) .done .done)))))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-19037877553598949) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-19037877553598949) splitn0 arean00 arean01
def cn1 : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨18009277736561678,[9, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45790304823811590,[9, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8258011477554666,[9, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) .done .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35377,[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-19037877553598949) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-19037877553598949) splitn arean0 arean1
end FifthStrict.CloudFourTree35377
