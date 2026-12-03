import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨24477844251116544,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨27270319325622016,[0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1255333088652800,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19054097372536576,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,477,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨24477844251116544,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨27270319325622016,[0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1255333088652800,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19054097372536576,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (527,477,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,477,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (527,477,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,477,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (527,477,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,477,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (527,477,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,477,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,477,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨24477844251116544,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨27270319325622016,[0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1255333088652800,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19054097372536576,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RLL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (527,477,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,477,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,477,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (527,478,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,478,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨29096572809839104,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨25637483082076672,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1569661108957184,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨15753877037054976,[0, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,0) (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,478,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LLL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (527,478,1,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,478,1,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨29096572809839104,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨25637483082076672,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨1569661108957184,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨15753877037054976,[0, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,0) (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,478,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨65643191515339520,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨6414402522588416,[0, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (527,480,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,480,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (527,480,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,480,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done)))

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (527,480,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,480,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,480,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨65643191515339520,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨6414402522588416,[0, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RLL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (527,480,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,480,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (527,480,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07LLL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (527,482,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,482,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (527,482,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,482,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (527,482,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,482,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RLL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (527,482,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,482,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (527,482,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,482,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,482,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,482,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (527,483,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,483,0,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,483,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (527,483,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,483,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,483,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,484,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LLL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (527,484,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,484,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,484,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨24019198012642560,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨24019198012642816,[0, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨24019198012642560,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨24019198012642560,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨24019198012642816,[0, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨24019198012642560,[7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,492,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,1179039625338073),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,492,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(309497901651244261,310382181370247816),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(309497901651244261,310382181370247816),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,2358079250676146),(309497901651244261,310382181370247816),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(309497901651244261,310382181370247816),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,2358079250676146),(309497901651244261,310382181370247816),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,2358079250676146),(309497901651244261,310382181370247816),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (527,497,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,497,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,2358079250676146),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,497,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B005
