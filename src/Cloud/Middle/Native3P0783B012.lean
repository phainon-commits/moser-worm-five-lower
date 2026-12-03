import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LLL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (783,1695,13,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,13,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (783,1695,14,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,14,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (783,1695,15,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,15,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (783,1695,16,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,16,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (783,1695,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (783,1695,17,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,17,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (783,1695,18,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,18,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LRL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (783,1695,19,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,19,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (783,1695,20,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,20,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (783,1695,21,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,21,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (783,1695,22,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,22,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,1695,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LRL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨17683891487306752,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨35502772122192896,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨18870930428428288,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (783,1697,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1697,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨17683891487306752,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨35502772122192896,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨18870930428428288,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (783,1697,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1697,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (783,1697,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LRL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨17683891487306752,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨35502772122192896,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨18870930428428288,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (783,1697,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1697,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨17683891487306752,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨35502772122192896,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨18870930428428288,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (783,1697,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1697,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (783,1697,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨17683891487306752,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨35502772122192896,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨18870930428428288,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (783,1697,4,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1697,4,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LRL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨17683891487306752,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨35502772122192896,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨18870930428428288,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (783,1697,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1697,5,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨17683891487306752,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨35502772122192896,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨18870930428428288,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (783,1697,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1697,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,1697,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨36028797018964224,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨36028797018963712,[0, 6, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (783,1699,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (783,1699,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨36028797018964224,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨36028797018963712,[0, 6, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05RRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (783,1699,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (783,1699,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (783,1699,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨36028797018964224,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨36028797018963712,[0, 6, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (783,1699,4,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,4,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (783,1699,5,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,5,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨36028797018964224,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨36028797018963712,[0, 6, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (783,1699,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (783,1699,7,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1699,7,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,1699,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 8, 0]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 7, 8, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,1700,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR08LLL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR08RLL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,1700,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 8, 0, 2, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09RLL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 8, 0]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 7, 8, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR09RRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 7, 8]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,1702,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 8, 0, 2, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RLL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,1702,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 8, 0, 2, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 11, 7, 8, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR11RRL : native3View.lookup (783,1702,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1702,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,1702,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 7, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR12LRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,1768559438007110),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR12LRR : native3View.lookup (783,1703,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1703,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR12RRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,1768559438007110),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,1703,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13LLL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (783,1703,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1703,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13LLR : native3View.lookup (783,1703,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1703,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 6, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,1703,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 7, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR14LRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,1768559438007110),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR14LRR : native3View.lookup (783,1704,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1704,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR14RRL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(0,1768559438007110),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,1704,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15LLL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR15LLL : native3View.lookup (783,1704,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1704,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR15LLR : native3View.lookup (783,1704,2,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1704,2,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,1179039625338073),(433297062311741966,434181342030745521),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,1704,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B012
