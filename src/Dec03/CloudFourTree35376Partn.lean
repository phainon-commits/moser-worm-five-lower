import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35376
def cn0 : Cut := ⟨35376,[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨8317228327960213,[4, 12, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14768814643471581,[4, 12, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9331833838644771,[8, 12, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14140570854762549,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25499146373088820,[8, 12, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (0,3) .done .done))) (.branch (0,0) .done (.branch (2,0) .done .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35376,[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4859587560635922,[9, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24860064138301070,[9, 2, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42337942338990943,[9, 2, 6, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35376,[(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-19037877553598949) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-19037877553598949) splitn arean0 arean1
end FifthStrict.CloudFourTree35376
