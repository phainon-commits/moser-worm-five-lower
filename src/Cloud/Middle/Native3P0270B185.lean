import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B185
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done)))) .done)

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

theorem source_R00 : hybridView.lookup (270,13653,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,13666,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨58703475382746880,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2485332694631424,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3443684037184512,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7425101923365120,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RLL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨58703475382746880,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2485332694631424,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3443684037184512,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7425101923365120,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (270,13842,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13842,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨58703475382746880,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2485332694631424,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3443684037184512,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7425101923365120,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (270,13842,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13842,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (270,13842,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨58703475382746880,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2485332694631424,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3443684037184512,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7425101923365120,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RLL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨58703475382746880,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2485332694631424,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3443684037184512,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7425101923365120,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (270,13842,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13842,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨58703475382746880,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2485332694631424,[7, 0, 8, 2, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3443684037184512,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7425101923365120,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (270,13842,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13842,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (270,13842,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done))

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (270,13843,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (270,13843,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (270,13843,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04RLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (270,13843,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RRL : native3View.lookup (270,13843,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (270,13843,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (270,13843,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (270,13843,6,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,6,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (270,13843,7,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,7,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (270,13843,8,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,8,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (270,13843,9,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,9,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,13843,10,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,10,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (270,13843,11,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,11,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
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

theorem source_R05 : hybridView.lookup (270,13843,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (270,13843,12,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,12,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (270,13843,13,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,13,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (270,13843,14,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,14,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (270,13843,15,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,15,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (270,13843,16,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,16,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,13843,17,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,17,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (270,13843,18,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,18,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (270,13843,19,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,19,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (270,13843,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (270,13843,20,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,20,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07LRL : native3View.lookup (270,13843,21,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,21,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (270,13843,22,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,22,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07RLL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RRL : native3View.lookup (270,13843,23,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,23,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (270,13843,24,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13843,24,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,13843,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (270,13844,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (270,13844,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (270,13844,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (270,13844,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (270,13844,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,13844,5,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,5,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (270,13844,6,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,6,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,13844,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (270,13844,7,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,7,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (270,13844,8,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,8,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (270,13844,9,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,9,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,13844,10,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,10,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (270,13844,11,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,11,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,13844,12,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,12,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,13844,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10LLL : native3View.lookup (270,13844,13,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,13,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10LRL : native3View.lookup (270,13844,14,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,14,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10RLL : native3View.lookup (270,13844,15,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,15,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10RRL : native3View.lookup (270,13844,16,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,16,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,13844,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (270,13844,17,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,17,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (270,13844,18,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,18,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11RLL : native3View.lookup (270,13844,19,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,19,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11RRL : native3View.lookup (270,13844,20,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13844,20,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)) .done) .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,13844,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (270,13847,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,13847,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,13847,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,13847,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (270,13847,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done .done)))

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (270,13847,4,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,4,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (270,13847,5,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,5,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (270,13847,6,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,6,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,13847,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (270,13847,7,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,7,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,13847,8,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,8,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,13847,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,13847,9,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,13847,9,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,13847,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B185
