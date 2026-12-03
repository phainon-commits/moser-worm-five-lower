import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B189
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR00LRL : native3View.lookup (270,15239,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR00RRL : native3View.lookup (270,15239,3,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,3,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,15239,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR01LLL : native3View.lookup (270,15239,4,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,4,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR01LLR : native3View.lookup (270,15239,5,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,5,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR01RLL : native3View.lookup (270,15239,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR01RLR : native3View.lookup (270,15239,7,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,7,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,15239,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR02RLL : native3View.lookup (270,15239,8,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,8,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR02RLR : native3View.lookup (270,15239,9,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15239,9,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,15239,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR03LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done) .done)) .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

theorem exactR03LLR : native3View.lookup (270,15265,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15265,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨50637954551592192,[12, 9, 0, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5849235197263616,[12, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨15570404289072128,[12, 9, 0, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,15265,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR04LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨50637954551592192,[12, 9, 0, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5849235197263616,[12, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨15570404289072128,[12, 9, 0, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,15265,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR05LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR05LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,15289,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR06LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR06LRL : native3View.lookup (270,15295,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15295,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR06RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done))

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,15295,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR07LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR07LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR07LRL : native3View.lookup (270,15295,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15295,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR07RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR07RRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR07RRL : native3View.lookup (270,15295,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15295,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,15295,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR08LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR08LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR08LLL : native3View.lookup (270,15295,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15295,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR08LLR : native3View.lookup (270,15295,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15295,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR08RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR08RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR08RLL : native3View.lookup (270,15295,5,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15295,5,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR08RLR : native3View.lookup (270,15295,6,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15295,6,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,15295,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,6458161865649291)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR09LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR09RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,15295,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(1076360310941548,2152720621883097),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR10LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(1076360310941548,2152720621883097),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(1076360310941548,2152720621883097),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-21757574346970227,-20397725950284588),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,15548,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

theorem exactR11LRL : native3View.lookup (270,15575,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15575,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,15575,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

theorem exactR12LLL : native3View.lookup (270,15575,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15575,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,15575,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (270,15596,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15596,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (270,15596,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15596,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (270,15596,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15596,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (270,15596,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15596,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,15596,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,15598,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR15LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (270,15598,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,15598,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (270,15598,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B189
