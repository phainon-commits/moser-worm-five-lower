import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (783,2324,10,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2324,10,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (783,2324,11,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2324,11,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4, 8]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (783,2324,12,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2324,12,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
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

theorem source_R00 : hybridView.lookup (783,2324,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR01LRL : native3View.lookup (783,2324,13,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2324,13,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR01RRL : native3View.lookup (783,2324,14,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2324,14,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (783,2324,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (783,2325,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (783,2325,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (783,2325,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (783,2325,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (783,2325,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (783,2325,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (783,2325,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (783,2325,6,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,6,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (783,2325,7,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,7,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (783,2325,8,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,8,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (783,2325,9,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,9,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 0 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (783,2325,10,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,10,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (783,2325,11,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,11,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,2325,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (783,2325,12,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,12,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (783,2325,13,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,13,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (783,2325,14,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,14,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (783,2325,15,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,15,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (783,2325,16,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,16,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (783,2325,17,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,17,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,2325,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (783,2325,18,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,18,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (783,2325,19,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,19,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (783,2325,20,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,20,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (783,2325,21,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,21,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (783,2325,22,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,22,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (783,2325,23,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2325,23,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,2325,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LRL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (783,2329,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2329,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (783,2329,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2329,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (783,2329,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2329,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (783,2329,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2329,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (783,2329,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LRL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (783,2329,8,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2329,8,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (783,2329,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LRL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (783,2329,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR09LL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09RRL : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR09RRL : native3View.lookup (783,2329,9,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2329,9,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,2329,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (783,2330,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (783,2330,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (783,2330,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (783,2330,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (783,2330,3,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,3,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (783,2330,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RRL : native3View.lookup (783,2330,5,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,5,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (783,2330,6,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,6,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (783,2330,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (783,2330,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (783,2330,8,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,8,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (783,2330,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (783,2330,9,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,9,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (783,2330,10,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2330,10,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (783,2330,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (783,2331,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2331,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (783,2331,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2331,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (783,2331,4,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2331,4,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (783,2331,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2331,5,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,2331,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (783,2331,8,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2331,8,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (783,2331,9,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2331,9,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (783,2331,10,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2331,10,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,2331,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B032
