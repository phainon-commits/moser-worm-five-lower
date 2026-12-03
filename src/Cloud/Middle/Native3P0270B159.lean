import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B159
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR00LLL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR00LLR : native3View.lookup (270,10381,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10381,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR00LRR : native3View.lookup (270,10381,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10381,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR00RLL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR00RLR : native3View.lookup (270,10381,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10381,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR00RRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR00RRL : native3View.lookup (270,10381,3,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10381,3,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR00RRR : native3View.lookup (270,10381,4,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10381,4,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,10381,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR01LLL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR01LLR : native3View.lookup (270,10384,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR01LRL : native3View.lookup (270,10384,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR01LRR : native3View.lookup (270,10384,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12378143575827807),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR01RRR : native3View.lookup (270,10384,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,10384,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR02LLL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR02LLR : native3View.lookup (270,10384,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR02LRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR02LRL : native3View.lookup (270,10384,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR02LRR : native3View.lookup (270,10384,6,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,6,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR02RLL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR02RRL : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,2358079250676146),(119377762065479929,120262041784483484),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12378143575827807),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR02RRR : native3View.lookup (270,10384,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10384,7,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,10384,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR03LLR : native3View.lookup (270,10386,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10386,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR03RLL : native3View.lookup (270,10386,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10386,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR03RLR : native3View.lookup (270,10386,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10386,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR03RRL : native3View.lookup (270,10386,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10386,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR03RRR : native3View.lookup (270,10386,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10386,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,10386,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR04LLR : native3View.lookup (270,10387,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR04LRR : native3View.lookup (270,10387,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR04RLR : native3View.lookup (270,10387,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,10387,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR05LLL : native3View.lookup (270,10387,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR05LRL : native3View.lookup (270,10387,4,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,4,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,10387,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR06LLR : native3View.lookup (270,10387,5,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,5,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06LRR : native3View.lookup (270,10387,6,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,6,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,10387,7,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,7,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06RRR : native3View.lookup (270,10387,8,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,8,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,10387,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR07LLL : native3View.lookup (270,10387,9,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,9,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR07LRL : native3View.lookup (270,10387,10,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,10,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR07RRL : native3View.lookup (270,10387,11,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10387,11,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,10387,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,10388,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,10388,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (270,10388,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (270,10388,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,10388,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,10388,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,10388,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (270,10388,5,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,5,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR10RLR : native3View.lookup (270,10388,6,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,6,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (270,10388,7,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,7,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (270,10388,8,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10388,8,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,10388,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (270,10456,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10456,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (270,10456,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10456,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done))

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,10456,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,10456,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (270,10456,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10456,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (270,10456,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10456,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,10456,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,10456,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 7]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,10456,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B159
