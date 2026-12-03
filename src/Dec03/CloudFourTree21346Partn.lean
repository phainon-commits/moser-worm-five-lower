import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21346
def cn0 : Cut := ⟨21346,[(7074237752028440,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨18821301176900957,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18591045242435619,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15688803793166553,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7570608835857816,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11385834989566988,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨21346,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨18821301176900957,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18591045242435619,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15688803793166553,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7570608835857816,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11385834989566988,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn100 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨21346,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨18821301176900957,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18591045242435619,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15688803793166553,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7570608835857816,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11385834989566988,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨21346,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn10 : WormCoverage.split cn10.box 4 (6458161865649291) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 4 (6458161865649291) splitn10 arean100 arean101
def cn11 : Cut := ⟨21346,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨18821301176900957,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18591045242435619,[0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15688803793166553,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7570608835857816,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11385834989566988,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21346,[(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (2719696793371278) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (2719696793371278) splitn1 arean10 arean11
def cn : Cut := ⟨21346,[(7074237752028440,9432317002704587),(113187804032455044,141484755040568805),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 1 (127336279536511924) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 1 (127336279536511924) splitn arean0 arean1
end FifthStrict.CloudFourTree21346
