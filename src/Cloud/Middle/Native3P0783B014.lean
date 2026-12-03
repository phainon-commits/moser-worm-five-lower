import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LLL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (783,1722,16,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1722,16,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (783,1722,17,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1722,17,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (783,1722,18,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1722,18,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (783,1722,19,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1722,19,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (783,1722,20,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1722,20,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (783,1722,21,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1722,21,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,1722,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LLL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (783,1722,22,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1722,22,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,1722,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 8, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (783,1736,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1736,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,1736,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (783,1736,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1736,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (783,1736,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1736,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,1736,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 8, 9]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,1736,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR05LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,1736,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (783,1756,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1756,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨2244944467133952,[0, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨24344668799022848,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨2523050863223808,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨24032608294098176,[10, 1, 11, 8, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13325946675780864,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨5586374938668288,[9, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨2244944467133952,[0, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨24344668799022848,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨2523050863223808,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨24032608294098176,[10, 1, 11, 8, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13325946675780864,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨5586374938668288,[9, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,1756,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨2244944467133952,[0, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨24344668799022848,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨2523050863223808,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨24032608294098176,[10, 1, 11, 8, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13325946675780864,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨5586374938668288,[9, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,1756,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR08LL : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 9]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨2244944467133952,[0, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨24344668799022848,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨2523050863223808,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨24032608294098176,[10, 1, 11, 8, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13325946675780864,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨5586374938668288,[9, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨2244944467133952,[0, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨24344668799022848,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨2523050863223808,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨24032608294098176,[10, 1, 11, 8, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13325946675780864,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨5586374938668288,[9, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (1,0) (.branch (1,3) .done .done) .done) .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,1756,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(0,3537118876014220),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (783,1760,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1760,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (783,1760,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1760,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,1760,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR10LLL : native3View.lookup (783,1760,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1760,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (783,1760,3,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1760,3,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,1760,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8, 12, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (783,1764,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1764,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,1764,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12LLL : native3View.lookup (783,1764,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1764,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (783,1764,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1764,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(3537118876014219,4716158501352293),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,1764,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 8]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(2358079250676146,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨5518318575283712,[9, 0, 2, 6, 1, 11, 7, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14343424576955136,[9, 2, 10, 1, 11, 8]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27857393610970112,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨1658876107348736,[0, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨22679581167370240,[10, 1, 7, 8, 0, 2]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,1766,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(0,3537118876014220),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (783,1767,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1767,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (783,1767,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1767,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,1767,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR15LLL : native3View.lookup (783,1767,2,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1767,2,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (783,1767,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1767,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,3537118876014219),(431528502873734856,432412782592738411),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,1767,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B014
