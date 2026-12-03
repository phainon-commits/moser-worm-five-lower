import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0015B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (15,1106,19,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,19,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (15,1106,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01L : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LLL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (15,1106,20,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,20,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (15,1106,21,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,21,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LRL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (15,1106,22,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,22,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (15,1106,23,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,23,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (15,1106,24,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,24,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (15,1106,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (15,1106,25,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,25,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (15,1106,26,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,26,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RRL : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (15,1106,27,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,27,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (15,1106,28,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1106,28,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (15,1106,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨1495202047109888,[5, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5963724077142016,[0, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27827540137720576,[1, 6, 4, 7, 0, 2, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36771127775955456,[0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done (.branch (0,1) .done .done))) .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (15,1190,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (15,1250,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (15,1266,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1266,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (15,1266,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done .done)))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (15,1271,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (15,1573,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 8]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (15,1573,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (15,1645,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4, 7, 8]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (15,1645,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (15,1645,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1645,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (15,1645,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (15,1764,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (15,1780,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨52054720858778880,[5, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20002873179149056,[8, 2, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LRL : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (15,1780,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,1780,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨52054720858778880,[5, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20002873179149056,[8, 2, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)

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

theorem source_R14 : hybridView.lookup (15,1780,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 6, 4, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(4716158501352293,9432317002704587),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨54224102940095488,[7, 0, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17833491097832448,[8, 2, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (15,1781,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0015B003
