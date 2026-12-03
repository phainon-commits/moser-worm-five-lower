import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B150
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR00LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR00LLL : native3View.lookup (113,5505,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (113,5505,5,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,5,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (113,5505,6,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,6,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,5505,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR01LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR01LLL : native3View.lookup (113,5505,7,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,7,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def boxR01LRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

theorem exactR01LRL : native3View.lookup (113,5505,8,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5505,8,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,5505,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,5505,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,2719696793371278),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 6, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,5505,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(64847179393594037,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR04L : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR04LL : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR04LRL : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,5509,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(64847179393594037,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR05L : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR05LL : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR05LLL : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR05LRL : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR05LRR : native3View.lookup (113,5513,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5513,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR05RL : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR05RLL : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR05RLR : native3View.lookup (113,5513,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5513,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR05RRL : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,5513,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06RRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR06RRL : native3View.lookup (113,5515,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5515,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,5515,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR07LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR07LRL : native3View.lookup (113,5515,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5515,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (113,5515,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5515,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,5515,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR08LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR08LRL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR08LRR : native3View.lookup (113,5517,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5517,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,5517,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR09LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR09LLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR09LLR : native3View.lookup (113,5517,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5517,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,5517,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(64847179393594037,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR10L : Box := [(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR10RL : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def boxR10RLL : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

theorem exactR10RLL : native3View.lookup (113,5522,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5522,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(64847179393594037,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R10 : hybridView.lookup (113,5522,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR11LLL : Box := [(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (113,5525,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5525,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,5525,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR12LLL : Box := [(63668139768255964,66026219018932111),(91965090776369723,95502209652383943),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR12LLL : native3View.lookup (113,5525,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5525,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(95502209652383943,99039328528398163),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,5525,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

theorem exactR13RLR : native3View.lookup (113,5530,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5530,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,5530,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

theorem exactR14RLL : native3View.lookup (113,5530,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5530,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (113,5530,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5530,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

theorem exactR14RRL : native3View.lookup (113,5530,3,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5530,3,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (113,5530,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,5530,4,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (113,5530,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,5530,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B150
