import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B101
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(64847179393594037,66026219018932111),(84890853024341283,91965090776369723),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def boxR00L : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def boxR00LL : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨54620523474797824,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨17437070563130112,[0, 8, 5, 10, 1, 11, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def boxR00LRL : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨54620523474797824,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨17437070563130112,[0, 8, 5, 10, 1, 11, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2690900777353873,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨54620523474797824,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨17437070563130112,[0, 8, 5, 10, 1, 11, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,3052,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (113,3064,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (113,3064,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,3064,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (113,3064,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (113,3064,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (113,3064,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,3064,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,3064,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (113,3064,5,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,5,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (113,3064,6,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,6,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,3064,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (113,3064,7,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,7,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (113,3064,8,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,8,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (113,3064,9,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3064,9,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,3064,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,3064,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨7504277499178240,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨64553316538749696,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨7504277499178240,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨64553316538749696,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,3072,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨7504277499178240,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨64553316538749696,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨7504277499178240,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨64553316538749696,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,3072,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 1, 3, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨7504277499178240,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨64553316538749696,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨7504277499178240,[8, 5, 10, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨64553316538749696,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,3072,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨29581660496407040,[4, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨42475933541520896,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (113,3120,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3120,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨29581660496407040,[4, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨42475933541520896,[0, 5, 1, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,3120,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨29581660496407040,[4, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨42475933541520896,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (113,3120,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3120,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨29581660496407040,[4, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨42475933541520896,[0, 5, 1, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,3120,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨24283346229838848,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨40072026200008960,[8, 5, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨7702221608080128,[10, 11, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (113,3130,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 3, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (113,3130,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,3130,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨24283346229838848,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨40072026200008960,[8, 5, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨7702221608080128,[10, 11, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,3130,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨24283346229838848,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨40072026200008960,[8, 5, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨7702221608080128,[10, 11, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (113,3130,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (113,3130,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (113,3130,4,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,4,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (113,3130,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,5,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,3130,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨24283346229838848,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨40072026200008960,[8, 5, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨7702221608080128,[10, 11, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (113,3130,6,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,6,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (113,3130,7,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3130,7,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,3130,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B101
