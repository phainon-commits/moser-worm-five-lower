import Dec03.CloudFourTree14918Partn0
import Dec03.CloudFourTree14918Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14918
def cn : Cut := ⟨14918,[(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (4079545190056917) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (4079545190056917) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree14918
