import Dec03.CloudFourTree16916Partn00
import Dec03.CloudFourTree16916Partn01
import Dec03.CloudFourTree16916Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree16916
def cn0 : Cut := ⟨16916,[(11790396253380733,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-17678029156913310),(10763603109415485,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (13992684042240131) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (13992684042240131) splitn0 arean00 arean01
def cn : Cut := ⟨16916,[(11790396253380733,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-13598483966856393),(10763603109415485,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-17678029156913310) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-17678029156913310) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree16916
