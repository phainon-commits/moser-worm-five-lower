import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35341
def cn0 : Cut := ⟨35341,[(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(4316023622026604,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 12, 9, 6, 4, 7]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35341,[(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(4316023622026604,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨21039632832228973,[0, 2, 12, 3, 1, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27979890626469469,[0, 8, 12, 3, 9, 4, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨319521818708246,[0, 8, 12, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨22718548760521246,[0, 8, 12, 3, 1, 4, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,1) .done .done) .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35341,[(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(4316023622026604,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (19037877553598947) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (19037877553598947) splitn arean0 arean1
end FifthStrict.CloudFourTree35341
