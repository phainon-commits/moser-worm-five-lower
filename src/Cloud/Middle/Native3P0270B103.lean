import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B103
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00LLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (270,8557,7,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8557,7,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8557,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01LLL : native3View.lookup (270,8557,8,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8557,8,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (270,8557,9,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8557,9,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (270,8557,10,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8557,10,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (270,8557,11,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8557,11,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8557,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)))

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR02LLR : native3View.lookup (270,8558,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8558,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02LRL : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR02LRR : native3View.lookup (270,8558,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8558,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8558,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8558,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04LL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04LLL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR04LLL : native3View.lookup (270,8559,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8559,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR04LLR : native3View.lookup (270,8559,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8559,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04LRL : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR04LRR : native3View.lookup (270,8559,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8559,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8559,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,8559,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06RL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06RLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (270,8560,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (270,8560,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done) .done)))

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,8560,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR07LLL : native3View.lookup (270,8560,2,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,2,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LLR : native3View.lookup (270,8560,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (270,8560,4,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,4,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (270,8560,5,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,5,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (270,8560,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (270,8560,7,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,7,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (270,8560,8,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,8,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (270,8560,9,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,9,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,8560,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR08L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (270,8560,10,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,10,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR08RLR : native3View.lookup (270,8560,11,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,11,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (270,8560,12,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,12,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8560,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09LLL : native3View.lookup (270,8560,13,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,13,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (270,8560,14,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,14,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (270,8560,15,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,15,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8560,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (270,8560,16,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,16,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (270,8560,17,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,17,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (270,8560,18,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,18,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (270,8560,19,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,19,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (270,8560,20,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,20,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8560,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11LLL : native3View.lookup (270,8560,21,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,21,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (270,8560,22,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,22,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (270,8560,23,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,23,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (270,8560,24,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,24,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8560,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR12LLL : native3View.lookup (270,8560,25,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8560,25,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8560,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

theorem exactR13LRR : native3View.lookup (270,8561,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8561,0,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8561,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR14LLR : native3View.lookup (270,8561,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8561,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR14RLL : native3View.lookup (270,8561,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8561,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR14RLR : native3View.lookup (270,8561,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8561,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8561,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR15RLL : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR15RLR : native3View.lookup (270,8561,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8561,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8561,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B103
