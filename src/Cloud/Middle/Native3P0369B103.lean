import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B103
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,3537118876014220),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RLL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (369,5402,9,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5402,9,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (369,5402,10,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5402,10,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,5402,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (369,5416,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5416,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨66788882193739520,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨5268711844188416,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,5416,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨66788882193739520,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨5268711844188416,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,5416,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (369,5416,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5416,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (369,5416,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5416,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨66788882193739520,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨5268711844188416,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,5416,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)) .done) .done)

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04LLR : native3View.lookup (369,5416,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5416,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨66788882193739520,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨5268711844188416,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,5416,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 11, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05LRL : Box := [(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(66026219018932111,70742377520284405),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨66589575879764480,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨5468018158163456,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,5419,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06LL : Box := [(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06LLL : Box := [(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (369,5448,8,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5448,8,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06LRL : Box := [(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06RL : Box := [(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06RLL : Box := [(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (369,5448,9,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5448,9,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06RRL : Box := [(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (369,5448,10,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5448,10,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(60131020892241743,61310060517579817),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,5448,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (369,5463,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5463,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨21386468980121088,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10045075724829696,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨25205049537524480,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨15420999795452672,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (369,5463,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5463,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨21386468980121088,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10045075724829696,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨25205049537524480,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨15420999795452672,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,62489100142917890),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,5463,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (369,5463,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5463,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 5, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (369,5463,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5463,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,62489100142917890),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 5, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,5463,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (369,5464,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (369,5464,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (369,5464,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (369,5464,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 1, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)))

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (369,5464,4,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,4,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,5464,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (369,5464,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,5464,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR11LL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR11LLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR11LLR : native3View.lookup (369,5464,6,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,6,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR11LRL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (369,5464,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,5464,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(62489100142917890,63668139768255964),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR12L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR12LL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR12LLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (369,5464,8,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,8,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR12LRL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (369,5464,9,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,9,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,5464,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63668139768255964),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (369,5464,10,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,10,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (369,5464,11,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,11,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 5, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done)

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

theorem source_R13 : hybridView.lookup (369,5464,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63668139768255964),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14LL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14LLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR14LLL : native3View.lookup (369,5464,12,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,12,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR14LLR : native3View.lookup (369,5464,13,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,13,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14LRL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (369,5464,14,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,14,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14RL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14RLL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (369,5464,15,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,15,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,5464,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(212227132560853208,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR15L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR15LL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR15LLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (369,5464,16,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,16,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (369,5464,17,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,17,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR15LRL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,0) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR15RL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR15RLL : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (369,5464,18,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5464,18,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,5464,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B103
