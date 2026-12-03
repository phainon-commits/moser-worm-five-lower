import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22895
def cn0 : Cut := ⟨22895,[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨151042195490304,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨13960426099974400,[2, 3, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26753764625906688,[0, 2, 10, 3, 1, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31192361116556544,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨22895,[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6, 4, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨22895,[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (19037877553598947) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (19037877553598947) splitn arean0 arean1
end FifthStrict.CloudFourTree22895
