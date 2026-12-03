import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree12705
def cn0 : Cut := ⟨12705,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨44159183616780764,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8707344403403893,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17048433098737520,[4, 5, 6, 7, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2142632919005757,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨12705,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨12705,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-19037877553598949) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-19037877553598949) splitn arean0 arean1
end FifthStrict.CloudFourTree12705
