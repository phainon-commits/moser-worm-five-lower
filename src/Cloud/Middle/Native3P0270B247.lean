import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B247
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,26947,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR01LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (270,26949,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (270,26949,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR01RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (270,26949,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR01RRR : native3View.lookup (270,26949,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,26949,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR02LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR02LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (270,26949,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR02LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (270,26949,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,5,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR02RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (270,26949,6,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,6,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (270,26949,7,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,7,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR02RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (270,26949,8,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,8,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (270,26949,9,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,9,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (270,26949,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (270,26949,10,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,10,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (270,26949,11,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,11,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR03LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (270,26949,12,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,12,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (270,26949,13,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,13,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR03RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (270,26949,14,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,14,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (270,26949,15,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,15,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR03RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (270,26949,16,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,16,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03RRR : native3View.lookup (270,26949,17,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26949,17,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (270,26949,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def boxR04LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

theorem exactR04LLR : native3View.lookup (270,26955,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26955,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,26955,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,-679924198342820),(1076360310941548,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (270,26955,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,26974,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR07LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR07LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (270,26974,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,26974,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (270,26974,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (270,26974,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,26974,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (270,26974,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR09LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (270,26974,4,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,4,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR09RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR09RLR : native3View.lookup (270,26974,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR09RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR09RRR : native3View.lookup (270,26974,6,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,6,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,26974,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (270,26974,7,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,7,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (270,26974,8,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,8,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (270,26974,9,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,9,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR10RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (270,26974,10,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26974,10,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(2152720621883097,4305441243766194),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,26974,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨9963112966889216,[11, 4, 7, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨5916491697230592,[11, 4, 7, 0, 8, 3, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9389003972143104,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25547886879380224,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14320103192903168,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4230686514232832,[0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨2690308815148800,[3, 1, 11, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨9963112966889216,[11, 4, 7, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨5916491697230592,[11, 4, 7, 0, 8, 3, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9389003972143104,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25547886879380224,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14320103192903168,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4230686514232832,[0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨2690308815148800,[3, 1, 11, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR11RLR : native3View.lookup (270,26980,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,26980,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨9963112966889216,[11, 4, 7, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨5916491697230592,[11, 4, 7, 0, 8, 3, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9389003972143104,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25547886879380224,[11, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14320103192903168,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4230686514232832,[0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨2690308815148800,[3, 1, 11, 6, 4, 7, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,26980,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨51803120110132736,[4, 0, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨13439304065641728,[8, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨2744579491995392,[8, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨601647599066368,[0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨3468942771091712,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨51803120110132736,[4, 0, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨13439304065641728,[8, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨2744579491995392,[8, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨601647599066368,[0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨3468942771091712,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) (.branch (1,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done) .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR12RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨51803120110132736,[4, 0, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨13439304065641728,[8, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨2744579491995392,[8, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨601647599066368,[0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨3468942771091712,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (270,27007,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR13LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR13LLR : native3View.lookup (270,27010,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,27010,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR13LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,27010,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,27023,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR15LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15LLR : native3View.lookup (270,27033,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,27033,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR15LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15LRL : native3View.lookup (270,27033,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,27033,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15LRR : native3View.lookup (270,27033,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,27033,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR15RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15RRR : native3View.lookup (270,27033,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,27033,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (270,27033,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B247
