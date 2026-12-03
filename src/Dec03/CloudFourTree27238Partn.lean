import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27238
def cn0 : Cut := ⟨27238,[(61310060517579817,66026219018932111),(339563412097365133,360786125353450453),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-6222229450098427,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨40493885825488863,[2, 1, 11, 12, 9, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨31563708212439072,[2, 7, 1, 11, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨27238,[(61310060517579817,66026219018932111),(339563412097365133,360786125353450453),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-6222229450098427,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨40493885825488863,[2, 1, 11, 12, 9, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨31563708212439072,[2, 7, 1, 11, 8, 4, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨27238,[(61310060517579817,66026219018932111),(339563412097365133,360786125353450453),(0,3537118876014220),(-21757574346970227,-10878787173485114),(-6222229450098427,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-16318180760227671) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-16318180760227671) splitn arean0 arean1
end FifthStrict.CloudFourTree27238
