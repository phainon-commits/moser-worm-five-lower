import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B146
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,3993,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,3993,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LL : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR02LLL : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (848,3993,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3993,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR02RLL : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (848,3993,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3993,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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

theorem source_R02 : hybridView.lookup (848,3993,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(0,3537118876014220),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,3994,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,3994,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR05LLL : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (848,3994,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3994,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (848,3994,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3994,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (848,3994,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,3996,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LLL : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07LLL : native3View.lookup (848,3996,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3996,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RLL : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (848,3996,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3996,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (848,3996,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3996,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,3996,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨49350466036851200,[9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1375055337639680,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11596981014221568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1944716491019520,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7790375158195968,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,4003,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨49350466036851200,[9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1375055337639680,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11596981014221568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1944716491019520,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7790375158195968,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,4003,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨49350466036851200,[9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1375055337639680,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11596981014221568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1944716491019520,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7790375158195968,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,4003,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨49350466036851200,[9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1375055337639680,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11596981014221568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1944716491019520,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7790375158195968,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,4003,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (848,4007,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4007,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (848,4007,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4007,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,4007,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (848,4007,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4007,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) .done .done)))) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,4007,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (848,4007,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4007,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (848,4007,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4007,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (848,4007,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4007,5,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,4007,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (2,3) .done .done) .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (848,4007,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4007,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨38288993176657920,[7, 10, 1, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6656338378933760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10139108948353792,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6316201863211264,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6500145718550272,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4156805952220928,[6, 2, 7, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) .done .done))) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,4007,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B146
