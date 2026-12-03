import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19395
def cn0 : Cut := ⟨19395,[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨34282136575982501,[0, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10854114797401714,[2, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7959336929607909,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8346567090093142,[0, 7, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10615438644842668,[4, 12, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨19395,[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨38773323841845562,[0, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12276075825188365,[2, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9002062857256547,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12006131513637461,[4, 12, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨19395,[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨34282136575982501,[0, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10854114797401714,[2, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7959336929607909,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8346567090093142,[0, 7, 1, 11, 4, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10615438644842668,[4, 12, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨19395,[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 3 (-19037877553598949) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 3 (-19037877553598949) splitn1 arean10 arean11
def cn : Cut := ⟨19395,[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (12916323731298582) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (12916323731298582) splitn arean0 arean1
end FifthStrict.CloudFourTree19395
