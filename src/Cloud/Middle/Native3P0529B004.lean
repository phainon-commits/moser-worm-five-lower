import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0529B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (529,631,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,631,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (529,631,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,631,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨48972272368379648,[10, 1, 11, 4, 0, 2]⟩,.terminal⟩,⟨⟨18514015128552192,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨4571306540996096,[0, 2, 10, 1, 12]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (529,631,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR01LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR01LLR : native3View.lookup (529,631,5,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,631,5,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨48972272368379648,[10, 1, 11, 4, 0, 2]⟩,.terminal⟩,⟨⟨18514015128552192,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨4571306540996096,[0, 2, 10, 1, 12]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (529,631,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR02LLR : native3View.lookup (529,639,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,639,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

def boxR02R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR02RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (529,639,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,639,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (529,639,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (529,639,4,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,639,4,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (529,639,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,639,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR03RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (529,639,6,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,639,6,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (529,639,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (529,648,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,648,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (529,648,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (529,648,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,1359848396685639),(-1076360310941549,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,1359848396685639),(-1076360310941549,0)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]

def boxR06LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR06LLL : native3View.lookup (529,648,3,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,648,3,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR06LLR : native3View.lookup (529,648,4,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,648,4,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(0,1359848396685639),(-1076360310941549,0)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]

def boxR06RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR06RLL : native3View.lookup (529,648,5,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,648,5,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (529,648,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨60466265103011072,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11591328934916864,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR07RRL : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (529,655,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (529,670,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (529,670,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (529,670,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (529,670,2,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,2,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09LRL : native3View.lookup (529,670,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (529,670,4,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,4,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (529,670,5,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,5,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (529,670,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (529,670,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,670,7,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (529,670,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (529,670,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨68414349277984256,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3643244759943680,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11RLL : native3View.lookup (529,693,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,693,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (529,693,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (529,706,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,706,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (529,706,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (529,706,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,706,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (529,706,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,706,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (529,706,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (529,706,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,706,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (529,706,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨8129301810025984,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19658824916250880,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨19194754960108800,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4559112597286400,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7380227731119616,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13135372023136256,[10, 1, 11, 3, 5, 0, 6, 2]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (529,719,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0529B004
