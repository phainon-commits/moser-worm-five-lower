import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0643B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (643,4063,4,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4063,4,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 3, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (643,4063,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 10]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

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

theorem source_R01 : hybridView.lookup (643,4066,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5, 10, 11]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR02RLR : native3View.lookup (643,4066,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4066,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR02RRR : native3View.lookup (643,4066,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4066,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (643,4066,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 10, 11]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR03RRL : native3View.lookup (643,4066,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4066,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR03RRR : native3View.lookup (643,4066,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4066,3,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (643,4066,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LRL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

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

def boxR04R : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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

theorem source_R04 : hybridView.lookup (643,4078,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 5, 4, 10]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR05RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (643,4087,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (643,4087,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (643,4087,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (643,4087,4,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,4,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (643,4087,5,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,5,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (643,4087,6,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,6,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (643,4087,7,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,7,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (643,4087,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (643,4087,10,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,10,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (643,4087,11,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,11,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (643,4087,12,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,12,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (643,4087,13,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4087,13,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨5156808668166400,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10972197036401920,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨24949871464100096,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19532462782452736,[2, 1, 3, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11446254086806784,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (643,4087,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (643,4089,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4089,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (643,4089,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4089,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (643,4089,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (643,4089,2,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4089,2,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (643,4089,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4089,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-13598483966856393,-12918559768513574),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨27559185615749632,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15692307791089408,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7806959155788288,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20999141475300608,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (643,4089,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (643,4101,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR10RRR : native3View.lookup (643,4101,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (643,4101,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 10, 11]⟩,(.rotate 6 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (643,4101,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (643,4101,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (643,4101,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (643,4101,4,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,4,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (643,4101,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (643,4101,6,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,6,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (643,4101,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR13LRL : native3View.lookup (643,4101,7,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,7,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (643,4101,8,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,8,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (643,4101,9,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,9,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (643,4101,10,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,10,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (643,4101,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (643,4101,11,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,11,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR14RRR : native3View.lookup (643,4101,12,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,12,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (643,4101,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (643,4101,13,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,13,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (643,4101,14,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,14,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (643,4101,15,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,15,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (643,4101,16,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,16,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (643,4101,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0643B014
