import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21892
def cn000 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨27780165610933023,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6327746116908992,[2, 7, 10, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11510858434534043,[2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26438823875551877,[5, 12, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (1,1) .done .done) (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))))
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨197464354868285,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31764000180625800,[5, 12, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40096129502433850,[4, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done))
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (-19037877553598949) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (-19037877553598949) splitn00 arean000 arean001
def cn01 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨23465171047721868,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1004137415778760,[4, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨40182530614018375,[2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7405754960408931,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (1,0) .done .done) (.branch (1,0) (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done)))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-13598483966856393) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-13598483966856393) splitn0 arean00 arean01
def cn100 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨9579030801451606,[2, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨193770580336779,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13359928209177054,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48924864446962496,[5, 12, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (1,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) (.branch (0,1) .done .done)))
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨7914662518341086,[5, 6, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9172775283991569,[4, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨41481255440139135,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11052764613797355,[4, 12, 0, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2436136181658788,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,3) .done .done) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,2) (.branch (1,0) .done .done) .done) (.branch (1,1) .done .done)) .done))) .done)
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn10 : WormCoverage.split cn10.box 3 (-19037877553598949) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 3 (-19037877553598949) splitn10 arean100 arean101
def cn11 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨20354455277332875,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21520355004310199,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6797852323496229,[5, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23384931432788630,[5, 12, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-13598483966856393) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-13598483966856393) splitn1 arean10 arean11
def cn : Cut := ⟨21892,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (12916323731298582) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (12916323731298582) splitn arean0 arean1
end FifthStrict.CloudFourTree21892
