import Dec03.CloudFourTree18154Partn0
import Dec03.CloudFourTree18154Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18154
def cn : Cut := ⟨18154,[(0,9432317002704587),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(12916323731298582,13992684042240130),(2719696793371278,10878787173485113),(10763603109415485,15069044353181679),(-1359848396685640,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (6799241983428195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (6799241983428195) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree18154
