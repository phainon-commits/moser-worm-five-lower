import Dec03.CloudFourTree21587Partn00
import Dec03.CloudFourTree21587Partn010
import Dec03.CloudFourTree21587Partn011
import Dec03.CloudFourTree21587Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21587
def cn01 : Cut := ⟨21587,[(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn01 : WormCoverage.split cn01.box 7 (-2719696793371279) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 7 (-2719696793371279) splitn01 arean010 arean011
def cn0 : Cut := ⟨21587,[(0,9432317002704587),(314803579965265592,318340698841279812),(0,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (7074237752028440) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (7074237752028440) splitn0 arean00 arean01
def cn : Cut := ⟨21587,[(0,9432317002704587),(314803579965265592,318340698841279812),(0,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 8 (4305441243766194) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (4305441243766194) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree21587
