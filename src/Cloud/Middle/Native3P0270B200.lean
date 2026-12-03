import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B200
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (270,17821,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17821,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (270,17821,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17821,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (270,17821,3,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17821,3,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (270,17821,4,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17821,4,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (270,17821,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,3) (.branch (2,1) .done .done) .done)) .done)) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,17821,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,17825,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (270,17825,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17825,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,17825,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (270,17825,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17825,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,17825,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,17828,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,17828,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (270,17828,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17828,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (270,17828,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17828,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (270,17828,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17828,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,17828,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (270,17828,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17828,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,17828,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (270,17828,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17828,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,17828,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,17838,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4, 7, 12, 0]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,17838,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (270,17838,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17838,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (270,17838,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17838,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,17838,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨21462134271494144,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨43368202374310656,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3277400048143104,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2748071426611200,[4, 7, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1201785917368832,[5, 1, 6, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,17840,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨21462134271494144,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨43368202374310656,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3277400048143104,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2748071426611200,[4, 7, 0, 9, 2, 5, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1201785917368832,[5, 1, 6, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,17840,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (270,17843,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17843,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (270,17843,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17843,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (270,17843,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17843,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,17843,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B200
