import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0268B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (268,3071,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3071,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R00 : hybridView.lookup (268,3071,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01LRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (268,3071,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3071,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (268,3071,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3071,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (268,3071,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R02 : hybridView.lookup (268,3071,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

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

theorem source_R03 : hybridView.lookup (268,3071,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04LRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (268,3071,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3071,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (268,3071,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (268,3071,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨52710003264303360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨19347590773624576,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,15917034942063990),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (268,3071,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR07RRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR07RRL : native3View.lookup (268,3161,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3161,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR07RRR : native3View.lookup (268,3161,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3161,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (268,3161,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR08RRL : native3View.lookup (268,3161,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3161,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (268,3161,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3161,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (268,3161,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR09RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(-5439393586742557,0),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR09RRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR09RRR : native3View.lookup (268,3161,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3161,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (268,3161,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR10LRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨3780412971012864,[8, 1, 4, 0]⟩,.terminal⟩,⟨⟨49061480884134400,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19215700182780672,[8, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (268,3341,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR11L : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR11RL : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR11RRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR11RRR : native3View.lookup (268,3346,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3346,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (268,3346,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,0),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12LLR : native3View.lookup (268,3365,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3365,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (268,3365,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3365,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (268,3365,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR13RL : Box := [(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR13RRL : Box := [(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR13RRR : native3View.lookup (268,3445,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3445,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (268,3445,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14RRL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

theorem exactR14RRR : native3View.lookup (268,3453,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3453,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (268,3453,0,0) = some boxR14 := by native_decide
end FifthStrict.CloudMiddle.Native3P0268B012
