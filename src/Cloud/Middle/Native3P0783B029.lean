import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (783,2283,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 7, 8, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00RLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (783,2283,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 7, 8, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,2283,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01LLL : native3View.lookup (783,2283,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (783,2283,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (783,2283,4,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,4,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (783,2283,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 8, 12, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (783,2283,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-10198862975142295),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (783,2283,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2283,7,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,2283,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,2284,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 8, 4, 12, 9]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) .done .done)))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 4, 8, 12, 9]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 8, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (0,0) .done (.branch (0,3) .done .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 4, 8, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,2284,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,2284,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 8]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,2284,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (783,2284,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2284,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (783,2284,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2284,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,2284,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR07LLL : native3View.lookup (783,2284,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2284,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LLR : native3View.lookup (783,2284,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2284,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (783,2284,4,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2284,4,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (783,2284,5,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2284,5,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,2284,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,2288,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 1, 11, 8, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,2288,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (783,2289,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2289,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LLR : native3View.lookup (783,2289,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2289,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (783,2289,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2289,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RLR : native3View.lookup (783,2289,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2289,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,2289,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (783,2289,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2289,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 7, 8, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (783,2289,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2289,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,2289,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12LLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR12RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR12RLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR12RLL : native3View.lookup (783,2289,6,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2289,6,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,2289,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR13RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨20927932890445824,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨51129661147482112,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,2289,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LLL : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (783,2291,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2291,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (783,2291,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2291,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LRL : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (783,2291,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2291,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (783,2291,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2291,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (0,1) .done .done))))

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (783,2291,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2291,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,2291,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LLL : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (783,2291,6,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2291,6,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (783,2291,7,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2291,7,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,2291,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B029
