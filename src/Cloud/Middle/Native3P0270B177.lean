import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B177
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR00LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (270,12976,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12976,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (270,12976,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12976,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done) .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR00RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (270,12976,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12976,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (270,12976,4,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12976,4,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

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

theorem source_R00 : hybridView.lookup (270,12976,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,12976,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(0,2152720621883097)]

def boxR02LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,2152720621883097)]

def boxR02RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (270,12987,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12987,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (270,12987,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,12987,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (270,12987,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR03LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR03RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,12987,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR04LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR04LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (270,13004,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13004,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨54472082703748096,[1, 4, 0, 9, 2, 3]⟩,.terminal⟩,⟨⟨17585511334179840,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,3) (.branch (0,3) .done .done) .done))

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,13004,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,13089,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,13089,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR07LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,13089,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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

theorem source_R08 : hybridView.lookup (270,13089,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (270,13089,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13089,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,13089,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR10RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,13090,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR11LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR11LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (270,13090,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13090,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,13090,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12RL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,13090,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR13LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (270,13090,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13090,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,13090,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,13091,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR15RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

def boxR15RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (270,13091,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13091,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (270,13091,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13091,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,13091,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B177
