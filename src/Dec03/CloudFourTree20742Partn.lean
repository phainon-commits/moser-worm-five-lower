import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20742
def cn0 : Cut := ⟨20742,[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(0,10611356628042660),(-21757574346970227,-19037877553598949),(8770024566268913,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 7, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨20742,[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(0,10611356628042660),(-21757574346970227,-19037877553598949),(8770024566268913,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(2152720621883097,6458161865649291)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨38561285100014576,[2, 6, 10, 1, 11, 4, 8]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨33496308937913359,[2, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨20742,[(2358079250676146,4716158501352293),(438602740625763297,440371300063770407),(0,10611356628042660),(-21757574346970227,-19037877553598949),(8770024566268913,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree20742
