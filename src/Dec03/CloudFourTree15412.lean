import Dec03.CloudFourTree15412Partn00
import Dec03.CloudFourTree15412Partn01
import Dec03.CloudFourTree15412Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15412
def cn0 : Cut := ⟨15412,[(0,2358079250676146),(440371300063770407,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12615187119478738),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (7074237752028440) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (7074237752028440) splitn0 arean00 arean01
def cn : Cut := ⟨15412,[(0,2358079250676146),(440371300063770407,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12615187119478738),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 8 (4305441243766194) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (4305441243766194) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree15412
