import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception00
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,219301370312881648),(-32636361520455340,-27196967933712784),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxWholeL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,215764251436867428),(-32636361520455340,-27196967933712784),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,219301370312881648),(-32636361520455340,-27196967933712784),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxWholeRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,219301370312881648),(-32636361520455340,-27196967933712784),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def boxWholeRLL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,219301370312881648),(-32636361520455340,-27196967933712784),(-2152720621883098,-1076360310941549),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleWholeRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryWholeRLL : EfficientHigh.check ruleWholeRLL boxWholeRLL = true := by decide +kernel

theorem areaWholeRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLL boxWholeRLL).symm.trans geometryWholeRLL) hit

def boxWholeRLR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,219301370312881648),(-32636361520455340,-27196967933712784),(-1076360310941549,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def boxWholeRLRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,219301370312881648),(-32636361520455340,-27196967933712784),(-1076360310941549,0),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def boxWholeRLRLL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,217532810874874538),(-32636361520455340,-27196967933712784),(-1076360310941549,0),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleWholeRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryWholeRLRLL : EfficientHigh.check ruleWholeRLRLL boxWholeRLRLL = true := by decide +kernel

theorem areaWholeRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLL boxWholeRLRLL).symm.trans geometryWholeRLRLL) hit

def boxWholeRLRLR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(217532810874874538,219301370312881648),(-32636361520455340,-27196967933712784),(-1076360310941549,0),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def boxWholeRLRLRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(217532810874874538,219301370312881648),(-32636361520455340,-27196967933712784),(-1076360310941549,-538180155470775),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleWholeRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRL : EfficientHigh.check ruleWholeRLRLRL boxWholeRLRLRL = true := by decide +kernel

theorem areaWholeRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRL boxWholeRLRLRL).symm.trans geometryWholeRLRLRL) hit

def boxWholeRLRLRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(217532810874874538,219301370312881648),(-32636361520455340,-27196967933712784),(-538180155470775,0),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def boxWholeRLRLRRL : Box := [(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(217532810874874538,219301370312881648),(-32636361520455340,-27196967933712784),(-538180155470775,0),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def boxWholeRLRLRRLL : Box := [(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(217532810874874538,219301370312881648),(-32636361520455340,-27196967933712784),(-538180155470775,0),(-32636361520455340,-27196967933712784),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleWholeRLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRRLL : EfficientHigh.check ruleWholeRLRLRRLL boxWholeRLRLRRLL = true := by decide +kernel

theorem areaWholeRLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRRLL boxWholeRLRLRRLL).symm.trans geometryWholeRLRLRRLL) hit

def boxWholeRLRLRRLR : Box := [(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(217532810874874538,219301370312881648),(-32636361520455340,-27196967933712784),(-538180155470775,0),(-32636361520455340,-27196967933712784),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleWholeRLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 7, 10, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryWholeRLRLRRLR : EfficientHigh.check ruleWholeRLRLRRLR boxWholeRLRLRRLR = true := by decide +kernel

theorem areaWholeRLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRRLR boxWholeRLRLRRLR).symm.trans geometryWholeRLRLRRLR) hit

theorem areaWholeRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRRL 6 hit with left | right
  · exact areaWholeRLRLRRLL p w left
  · exact areaWholeRLRLRRLR p w right

def boxWholeRLRLRRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(217532810874874538,219301370312881648),(-32636361520455340,-27196967933712784),(-538180155470775,0),(-32636361520455340,-27196967933712784),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleWholeRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRRR : EfficientHigh.check ruleWholeRLRLRRR boxWholeRLRLRRR = true := by decide +kernel

theorem areaWholeRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRRR boxWholeRLRLRRR).symm.trans geometryWholeRLRLRRR) hit

theorem areaWholeRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRR 0 hit with left | right
  · exact areaWholeRLRLRRL p w left
  · exact areaWholeRLRLRRR p w right

theorem areaWholeRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLR 4 hit with left | right
  · exact areaWholeRLRLRL p w left
  · exact areaWholeRLRLRR p w right

theorem areaWholeRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRL 2 hit with left | right
  · exact areaWholeRLRLL p w left
  · exact areaWholeRLRLR p w right

def boxWholeRLRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,219301370312881648),(-32636361520455340,-27196967933712784),(-1076360310941549,0),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleWholeRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryWholeRLRR : EfficientHigh.check ruleWholeRLRR boxWholeRLRR = true := by decide +kernel

theorem areaWholeRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRR boxWholeRLRR).symm.trans geometryWholeRLRR) hit

theorem areaWholeRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLR 5 hit with left | right
  · exact areaWholeRLRL p w left
  · exact areaWholeRLRR p w right

theorem areaWholeRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRL 4 hit with left | right
  · exact areaWholeRLL p w left
  · exact areaWholeRLR p w right

def boxWholeRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(215764251436867428,219301370312881648),(-32636361520455340,-27196967933712784),(-2152720621883098,0),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleWholeRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryWholeRR : EfficientHigh.check ruleWholeRR boxWholeRR = true := by decide +kernel

theorem areaWholeRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRR boxWholeRR).symm.trans geometryWholeRR) hit

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeR 8 hit with left | right
  · exact areaWholeRL p w left
  · exact areaWholeRR p w right

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 2 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (131,1463,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception00
