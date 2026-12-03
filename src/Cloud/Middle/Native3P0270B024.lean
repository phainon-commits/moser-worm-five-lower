import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR00RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,7495,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR01RLL : native3View.lookup (270,7498,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7498,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR01RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR01RRL : native3View.lookup (270,7498,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7498,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,7498,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR02RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR02RRL : native3View.lookup (270,7501,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7501,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,7501,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR03LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR03LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR03RLL : native3View.lookup (270,7501,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7501,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,7501,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,7586,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

theorem exactR05LLL : native3View.lookup (270,7586,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7586,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

theorem exactR05LRR : native3View.lookup (270,7586,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7586,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR05RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,7586,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR06LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

theorem exactR06LLL : native3View.lookup (270,7593,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7593,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR06LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR06RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

theorem exactR06RRR : native3View.lookup (270,7593,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7593,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,7593,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,7600,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR08LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR08LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

theorem exactR08LRR : native3View.lookup (270,7600,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7600,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR08RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

theorem exactR08RLL : native3View.lookup (270,7600,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7600,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR08RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,7600,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR09LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def boxR09LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 5, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

theorem exactR09LRR : native3View.lookup (270,7600,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7600,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,5381801554707742)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,7600,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR10LLR : native3View.lookup (270,7606,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7606,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR10LRL : native3View.lookup (270,7606,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7606,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,7606,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR11LRL : native3View.lookup (270,7606,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7606,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,7606,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR12LRL : native3View.lookup (270,7609,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7609,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR12LRR : native3View.lookup (270,7609,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7609,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,7609,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR13LLL : native3View.lookup (270,7609,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7609,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR13LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR13LRL : native3View.lookup (270,7609,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7609,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR13LRR : native3View.lookup (270,7609,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7609,4,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,7609,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR14LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done) .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR14LRR : native3View.lookup (270,7611,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7611,0,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,7611,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR15LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR15LRL : native3View.lookup (270,7611,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7611,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR15LRR : native3View.lookup (270,7611,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,7611,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,7611,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B024
