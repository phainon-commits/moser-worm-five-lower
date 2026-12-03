import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B140
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00RRL : native3View.lookup (270,9451,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9451,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (270,9451,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9451,1,0),boxR00RRR,exactR00RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,9451,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (270,9451,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9451,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done) .done)) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,9451,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (270,9451,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9451,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (270,9451,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9451,4,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,9451,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨25586240717096192,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨38085928090953728,[4, 0, 2, 8, 3, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8385425229878016,[6, 4, 0, 2, 8, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (270,9451,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9451,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,9451,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨38344529036260864,[0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8184853693084928,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩,⟨⟨25528211308582144,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (270,9465,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9465,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (270,9465,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9465,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨38344529036260864,[0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8184853693084928,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩,⟨⟨25528211308582144,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,9465,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨38344529036260864,[0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8184853693084928,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩,⟨⟨25528211308582144,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (270,9465,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9465,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,9465,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9465,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨38344529036260864,[0, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8184853693084928,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩,⟨⟨25528211308582144,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,9465,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨15242308386925824,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨19044068160531712,[6, 4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨37771217490470400,[6, 4, 7, 0, 2, 8, 5, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (270,9491,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9491,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,9491,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9491,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (270,9491,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9491,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (270,9491,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9491,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,9491,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,7534522176590839),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨20677395704744704,[6, 4, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨51380198333183232,[6, 4, 0, 2, 3, 5, 1]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (270,9497,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (270,9497,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,7534522176590839),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨20677395704744704,[6, 4, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨51380198333183232,[6, 4, 0, 2, 3, 5, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (270,9497,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (270,9497,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,9497,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,7534522176590839),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨20677395704744704,[6, 4, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨51380198333183232,[6, 4, 0, 2, 3, 5, 1]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (270,9497,7,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,7,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (270,9497,8,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,8,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,7534522176590839),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨20677395704744704,[6, 4, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨51380198333183232,[6, 4, 0, 2, 3, 5, 1]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,9497,9,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,9,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (270,9497,10,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,10,0),boxR08RRR,exactR08RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,9497,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(6458161865649291,7534522176590839),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨20677395704744704,[6, 4, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨51380198333183232,[6, 4, 0, 2, 3, 5, 1]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,9497,11,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,11,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,9497,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,7534522176590839),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨20677395704744704,[6, 4, 0, 2, 8, 5, 1]⟩,.terminal⟩,⟨⟨51380198333183232,[6, 4, 0, 2, 3, 5, 1]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (270,9497,12,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9497,12,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,9497,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,9507,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9507,0,0),boxR11RRR,exactR11RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,9507,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 6, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,9507,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9507,1,0),boxR12RRR,exactR12RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,9507,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (270,9507,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9507,2,0),boxR13RRR,exactR13RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,9507,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,9507,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9507,3,0),boxR14RRR,exactR14RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,9507,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨26899481071779840,[6, 4, 7, 12, 0, 2, 5, 10, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨980820415542016,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨18586384894490112,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1099080536643840,[10, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14333377065160960,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1289287224337408,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨8869162829973760,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,1) .done .done))) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨26899481071779840,[6, 4, 7, 12, 0, 2, 5, 10, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨980820415542016,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨18586384894490112,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1099080536643840,[10, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14333377065160960,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1289287224337408,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨8869162829973760,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (270,9512,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9512,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨26899481071779840,[6, 4, 7, 12, 0, 2, 5, 10, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨980820415542016,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨18586384894490112,[11, 6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1099080536643840,[10, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14333377065160960,[6, 4, 7, 12, 0, 9, 5, 10, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1289287224337408,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨8869162829973760,[5, 1, 11, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,9512,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B140
