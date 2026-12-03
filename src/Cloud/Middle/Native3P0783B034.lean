import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (783,2342,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2342,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (783,2342,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2342,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (783,2342,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (783,2346,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2346,0,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (783,2346,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2346,1,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (783,2346,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (783,2346,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2346,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (783,2346,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2346,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) (.branch (2,3) .done .done) .done)))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (783,2346,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2346,4,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (783,2346,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (783,2346,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2346,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,2346,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (783,2346,6,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2346,6,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,2346,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (783,2347,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (783,2347,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (783,2347,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (783,2347,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,2347,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (783,2347,4,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,4,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (783,2347,5,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,5,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (783,2347,6,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,6,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (783,2347,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (783,2347,7,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,7,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LLR : native3View.lookup (783,2347,8,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,8,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (783,2347,9,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,9,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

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

theorem source_R07 : hybridView.lookup (783,2347,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (783,2347,10,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,10,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08LLR : native3View.lookup (783,2347,11,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,11,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (783,2347,12,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,12,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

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

theorem source_R08 : hybridView.lookup (783,2347,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 7, 8, 12, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR09RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR09RLL : native3View.lookup (783,2347,13,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,13,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (783,2347,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 7, 8, 12, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR10RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR10RLL : native3View.lookup (783,2347,14,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2347,14,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨51259767595415296,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨20797826442512640,[0, 6, 1, 8]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (783,2347,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨40519104624319744,[7, 8, 0, 2, 6, 1]⟩,.terminal⟩,⟨⟨1574225532112128,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨14524807009057536,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨15439456872438528,[0, 6, 1, 7, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(442139859501777517,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 7, 4, 8, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,4716158501352293),(442139859501777517,445676978377791737),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,2354,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨40519104624319744,[7, 8, 0, 2, 6, 1]⟩,.terminal⟩,⟨⟨1574225532112128,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨14524807009057536,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨15439456872438528,[0, 6, 1, 7, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(442139859501777517,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(0,4716158501352293),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 4, 8, 12, 9]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 4 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,4716158501352293),(442139859501777517,445676978377791737),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,2354,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨40037255859046144,[0, 2, 6, 1, 7, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3179971626756608,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨8083195161450752,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨20757171390674432,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,2450,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (783,2451,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2451,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LRL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR14LRR : native3View.lookup (783,2451,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2451,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨61480171742674688,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨10577422295253248,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,2451,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (783,2451,2,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2451,2,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LRL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (783,2451,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2451,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨61480171742674688,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨10577422295253248,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,2451,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B034
