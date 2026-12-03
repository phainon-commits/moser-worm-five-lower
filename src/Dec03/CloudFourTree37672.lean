import Dec03.CloudFourTree37672Partn0
import Dec03.CloudFourTree37672Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37672
def cn : Cut := ⟨37672,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5084608384270441,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-10763603109415486,-9687242798473938),(2719696793371278,3059658892542687),(-2152720621883098,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 4 (-6996342021120067) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (-6996342021120067) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree37672
