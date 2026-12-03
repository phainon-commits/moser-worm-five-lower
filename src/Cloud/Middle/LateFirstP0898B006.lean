import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0898B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(5381801554707742,6458161865649291)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (898,3457,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR01RLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR01RLRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,217532810874874538),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR01RLRLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLRLL : EfficientHigh.check ruleR01RLRLL boxR01RLRLL = true := by decide +kernel

theorem areaR01RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLL boxR01RLRLL).symm.trans geometryR01RLRLL) hit

def boxR01RLRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def boxR01RLRLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def boxR01RLRLRLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR01RLRLRLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLRLRLL : EfficientHigh.check ruleR01RLRLRLL boxR01RLRLRLL = true := by decide +kernel

theorem areaR01RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRLL boxR01RLRLRLL).symm.trans geometryR01RLRLRLL) hit

def boxR01RLRLRLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def boxR01RLRLRLRL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR01RLRLRLRL : FullHigh.Rule := .corner [⟨⟨53359808838572544,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLRLRLRL : EfficientHigh.check ruleR01RLRLRLRL boxR01RLRLRLRL = true := by decide +kernel

theorem areaR01RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRLRL boxR01RLRLRLRL).symm.trans geometryR01RLRLRLRL) hit

def boxR01RLRLRLRR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,4843621399236968)]

def ruleR01RLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 3, 10]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01RLRLRLRR : EfficientHigh.check ruleR01RLRLRLRR boxR01RLRLRLRR = true := by decide +kernel

theorem areaR01RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRLRR boxR01RLRLRLRR).symm.trans geometryR01RLRLRLRR) hit

theorem areaR01RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLRLR 0 hit with left | right
  · exact areaR01RLRLRLRL p w left
  · exact areaR01RLRLRLRR p w right

theorem areaR01RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLRL 4 hit with left | right
  · exact areaR01RLRLRLL p w left
  · exact areaR01RLRLRLR p w right

def boxR01RLRLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(217532810874874538,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4843621399236968,5381801554707742)]

def ruleR01RLRLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLRLRR : EfficientHigh.check ruleR01RLRLRR boxR01RLRLRR = true := by decide +kernel

theorem areaR01RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRR boxR01RLRLRR).symm.trans geometryR01RLRLRR) hit

theorem areaR01RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLR 8 hit with left | right
  · exact areaR01RLRLRL p w left
  · exact areaR01RLRLRR p w right

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRL 2 hit with left | right
  · exact areaR01RLRLL p w left
  · exact areaR01RLRLR p w right

def boxR01RLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 5 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(5381801554707742,6458161865649291)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[11, 0, 2, 1, 10]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (898,3457,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-6961864624100739,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (898,3457,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8174699135846361,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(-8174699135846361,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨37501690683975168,[2, 1, 10, 4, 11, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15975955699340800,[0, 2, 12, 1, 10, 11]⟩,.terminal⟩,⟨⟨18579947654611968,[0, 2, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8174699135846361,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8174699135846361,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,4843621399236968)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 12, 1, 8, 10, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-8174699135846361,-4305441243766195),(-5439393586742557,-2719696793371279),(4843621399236968,5381801554707742)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨37501690683975168,[2, 1, 10, 4, 11, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15975955699340800,[0, 2, 12, 1, 10, 11]⟩,.terminal⟩,⟨⟨18579947654611968,[0, 2, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (898,3486,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(374934600857507334,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-7624092648283746,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (898,3486,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-20077768435333991,-16318180760227671),(-8065493690354060,-5988227457491838),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-20077768435333991,-16318180760227671),(-8065493690354060,-5988227457491838),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-20077768435333991,-16318180760227671),(-8065493690354060,-5988227457491838),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR05RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-20077768435333991,-18197974597780831),(-8065493690354060,-5988227457491838),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 2, 1, 9, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-18197974597780831,-16318180760227671),(-8065493690354060,-5988227457491838),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 9, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (898,3723,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-20037463740684817,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def boxR06L : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-20037463740684817,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-20037463740684817,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def boxR06RL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,-1883630544147711),(-20037463740684817,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def boxR06RLL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,-1883630544147711),(-20037463740684817,-18177822250456244),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 2, 1, 9, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-2152720621883098,-1883630544147711),(-18177822250456244,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1883630544147711,-1614540466412324),(-20037463740684817,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1883630544147711,-1614540466412324),(-20037463740684817,-18177822250456244),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-1883630544147711,-1614540466412324),(-18177822250456244,-16318180760227671),(-8548415038684969,-6335410313053800),(-8159090380113836,-5439393586742557),(4305441243766194,6419477746290030)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (898,3723,1,0) = some boxR06 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0898B006
