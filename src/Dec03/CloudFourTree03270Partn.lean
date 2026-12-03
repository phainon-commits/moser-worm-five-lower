import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree03270
def cn0 : Cut := ⟨3270,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨15355835970709072,[0, 1, 3, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨41318259114073374,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10577733078188174,[0, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4805765874957314,[0, 9, 8, 5, 1, 3, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨3270,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(0,2152720621883097)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨3270,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨15355835970709072,[0, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41318259114073374,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10577733078188174,[0, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4805765874957314,[0, 9, 8, 5, 1, 3, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,0) (.branch (0,1) .done .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨3270,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (2152720621883097) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (2152720621883097) splitn1 arean10 arean11
def cn : Cut := ⟨3270,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (10763603109415485) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (10763603109415485) splitn arean0 arean1
end FifthStrict.CloudFourTree03270
