import Dec03.CloudFourTree35531Partn0
import Dec03.CloudFourTree35531Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35531
def cn : Cut := ⟨35531,[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-4305441243766195) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree35531
