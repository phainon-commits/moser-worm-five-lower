import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception10
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxWholeL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 11, 6]⟩,.terminal⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(8842797190035550,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 0, 9, 8]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 2 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (369,4142,0,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception10
