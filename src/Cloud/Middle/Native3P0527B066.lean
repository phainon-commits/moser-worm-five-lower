import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B066
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LLL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (527,4356,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4356,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (527,4356,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4356,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (527,4356,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4356,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,4356,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,0),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,4356,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,4356,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03LRL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,4371,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,4371,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (527,4381,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4381,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,4381,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (527,4381,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4381,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (527,4381,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4381,2,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,4381,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (527,4384,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4384,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,4384,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08LL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (527,4384,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4384,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,4384,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,3537118876014220),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (527,4387,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4387,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(0,3537118876014220),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (527,4387,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4387,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,4387,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (527,4387,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4387,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (527,4387,3,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4387,3,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(16506554754733027,18864634005409174),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,4387,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (527,4389,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (527,4389,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,4389,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (527,4389,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (527,4389,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (0,1) .done .done)) .done)

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (527,4389,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,4389,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (527,4389,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (527,4389,6,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,6,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done)))

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (527,4389,7,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,7,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,4389,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR14LLR : native3View.lookup (527,4389,8,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,8,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (527,4389,9,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,9,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RLL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (527,4389,10,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4389,10,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,4389,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-19037877553598949),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 4, 5, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LRL : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,18864634005409174),(307729342213237151,309497901651244261),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(15069044353181679,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 4, 5, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,4389,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B066
