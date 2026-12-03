import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0992B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (992,685,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 1, 10]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(215764251436867428,217532810874874538),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (992,685,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 10]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (2,1) .done .done) .done)))))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def boxR02RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 5, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (992,686,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 9, 1, 4, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(217532810874874538,219301370312881648),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 9, 1, 5, 10]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (992,696,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR04LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨13736969811713024,[5, 10, 0, 11, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13928491178473472,[0, 2, 12, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16491274708312064,[1, 4, 10, 0, 11, 2, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4828386958348544,[4, 10, 0, 11, 2, 9, 3]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3002240471694848,[3, 4, 10, 0, 6, 2, 12, 1]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20070230909385984,[4, 10, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR04LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR04LRR : native3View.lookup (992,708,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,708,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨13736969811713024,[5, 10, 0, 11, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13928491178473472,[0, 2, 12, 9, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16491274708312064,[1, 4, 10, 0, 11, 2, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4828386958348544,[4, 10, 0, 11, 2, 9, 3]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3002240471694848,[3, 4, 10, 0, 6, 2, 12, 1]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20070230909385984,[4, 10, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (992,708,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (992,757,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 3, 8, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (992,757,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (992,761,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 9, 1, 3, 5, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (992,761,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-6996342021120067,-6458161865649292)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 9, 1, 3, 8, 4, 10]⟩,(.cut 0 6 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (992,761,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR10LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR10LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done))

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (992,837,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR11LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 4, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 1, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(221069929750888758,222838489188895868),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 1, 8, 4, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (992,837,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (992,867,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,867,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (992,867,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,867,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (992,867,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 3, 8, 4, 5, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (992,867,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,867,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (992,867,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,867,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 3, 8, 4, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 1, 3, 8, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (992,867,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (992,939,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,939,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (992,939,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,939,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (992,939,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (992,939,2,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,939,2,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (992,939,3,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,939,3,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (992,939,4,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(992,939,4,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 3, 8, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 3, 8, 5, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (992,939,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0992B002
