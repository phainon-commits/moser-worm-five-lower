import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0659B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,2152720621883097)]

def boxR00RLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (659,917,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (659,937,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,0,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (659,937,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (659,937,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (659,937,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (659,937,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLL : native3View.lookup (659,937,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LLR : native3View.lookup (659,937,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (659,937,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (659,937,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,5,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (659,937,6,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,6,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (659,937,7,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,937,7,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 8, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (659,937,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨39190316824918784,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨32867277213009152,[0, 2, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR05LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (659,939,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,939,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨39190316824918784,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨32867277213009152,[0, 2, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR05RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (659,939,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,939,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (659,939,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,939,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (659,939,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨39190316824918784,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨32867277213009152,[0, 2, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR06LRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (659,939,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,939,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨39190316824918784,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨32867277213009152,[0, 2, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR06RRL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (659,939,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,939,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (659,939,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR07LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(0,2719696793371278),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (659,941,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,941,0,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done))) .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,4305441243766194)]

theorem exactR07RRL : native3View.lookup (659,941,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,941,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (659,941,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR08LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (659,941,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,941,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(0,2719696793371278),(0,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (659,941,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,941,3,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR08RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,4305441243766194)]

theorem exactR08RLL : native3View.lookup (659,941,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,941,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (659,941,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,2719696793371278),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (659,941,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,941,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (659,941,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 10, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (659,943,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (659,943,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,943,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done .done)))) .done)) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (659,943,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (659,943,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 10, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal)))⟩] (.branch (2,1) .done .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (659,950,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,950,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 8, 5, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (659,950,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (659,950,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,950,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 8, 5, 10, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 8, 5, 10, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (659,950,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (659,952,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,952,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (659,952,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0659B001
