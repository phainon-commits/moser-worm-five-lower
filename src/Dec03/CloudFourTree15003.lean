import Dec03.CloudFourTree15003Partn0
import Dec03.CloudFourTree15003Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15003
def cn : Cut := ⟨15003,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 4 (-6996342021120067) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (-6996342021120067) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree15003
