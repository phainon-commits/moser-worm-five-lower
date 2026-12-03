import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (832,259,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR01LRL : native3View.lookup (832,259,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,259,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR01R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (832,259,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (832,273,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (832,273,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,273,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (832,273,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,273,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (832,273,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,274,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (832,274,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,274,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,274,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨42813814856217600,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨21732417948556032,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨7511361233154304,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (832,281,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨42813814856217600,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨21732417948556032,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨7511361233154304,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (832,281,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨42813814856217600,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨21732417948556032,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨7511361233154304,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 3, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (832,281,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (832,295,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (832,295,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (832,295,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

theorem exactR12LLL : native3View.lookup (832,295,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,295,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (832,295,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,296,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(4079545190056917,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,296,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨43184576684387840,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21844773758211328,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨7028243595328768,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,300,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B001
