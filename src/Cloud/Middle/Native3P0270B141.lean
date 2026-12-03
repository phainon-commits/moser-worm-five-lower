import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B141
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨35592873634497536,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15227162191708416,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨19156096227612672,[4, 0, 2, 8, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2081461984109312,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨35592873634497536,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15227162191708416,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨19156096227612672,[4, 0, 2, 8, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2081461984109312,[0, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,9523,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨35592873634497536,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15227162191708416,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨19156096227612672,[4, 0, 2, 8, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2081461984109312,[0, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,9523,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨35592873634497536,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15227162191708416,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨19156096227612672,[4, 0, 2, 8, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2081461984109312,[0, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (270,9523,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9523,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,9523,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨35592873634497536,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15227162191708416,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨19156096227612672,[4, 0, 2, 8, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2081461984109312,[0, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (270,9523,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9523,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,9523,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨1755193363386624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨39810467633626624,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨209179403861760,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨30282753637052928,[2, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,3537118876014220),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (270,9540,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9540,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,9540,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨1755193363386624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨39810467633626624,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨209179403861760,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨30282753637052928,[2, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,9540,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨1755193363386624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨39810467633626624,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨209179403861760,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨30282753637052928,[2, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (270,9540,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9540,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,9540,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨1755193363386624,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨39810467633626624,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩,⟨⟨209179403861760,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨30282753637052928,[2, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (270,9540,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9540,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,9540,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨45948134527009024,[1, 6, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨26109459510918912,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LRL : native3View.lookup (270,9574,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9574,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LRR : native3View.lookup (270,9574,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9574,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨45948134527009024,[1, 6, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨26109459510918912,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (270,9574,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨45948134527009024,[1, 6, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨26109459510918912,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (270,9574,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9574,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,9574,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9574,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) (.branch (1,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,9574,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (270,9577,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9577,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR10RRR : native3View.lookup (270,9577,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9577,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,9577,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (270,9577,4,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9577,4,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,9577,5,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9577,5,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,9577,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (270,9577,6,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9577,6,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨37355468402395648,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨17157406200687360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨17544719434844928,[6, 4, 0, 2, 8, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,9577,7,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9577,7,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,9577,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (270,9587,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9587,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,9587,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,9587,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,9587,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9587,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,9587,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B141
