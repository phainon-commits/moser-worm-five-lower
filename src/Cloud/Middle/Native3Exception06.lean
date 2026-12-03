import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception06
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxWholeL : Box := [(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def boxWholeRL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]

def ruleWholeRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 10]⟩,.terminal⟩] .done

theorem geometryWholeRL : EfficientHigh.check ruleWholeRL boxWholeRL = true := by decide +kernel

theorem areaWholeRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRL boxWholeRL).symm.trans geometryWholeRL) hit

def boxWholeRR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-9687242798473938,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]

def ruleWholeRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7, 10]⟩,.terminal⟩] .done

theorem geometryWholeRR : EfficientHigh.check ruleWholeRR boxWholeRR = true := by decide +kernel

theorem areaWholeRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRR boxWholeRR).symm.trans geometryWholeRR) hit

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeR 6 hit with left | right
  · exact areaWholeRL p w left
  · exact areaWholeRR p w right

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 1 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (243,192,3,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception06
