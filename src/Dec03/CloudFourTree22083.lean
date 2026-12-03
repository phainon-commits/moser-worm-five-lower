import Dec03.CloudFourTree22083Partn00
import Dec03.CloudFourTree22083Partn01
import Dec03.CloudFourTree22083Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22083
def cn0 : Cut := ⟨22083,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 4 (-6996342021120067) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 4 (-6996342021120067) splitn0 arean00 arean01
def cn : Cut := ⟨22083,[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (8839014578456653) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (8839014578456653) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree22083
