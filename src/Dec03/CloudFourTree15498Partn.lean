import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15498
def cn0 : Cut := ⟨15498,[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10064563022166321),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 5, 2, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15498,[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10064563022166321),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨10722756757831927,[4, 9, 5, 2, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15266044987422574,[4, 0, 9, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨20106839783418216,[4, 9, 5, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25961952509255217,[4, 5, 2, 6, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15498,[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10064563022166321),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree15498
