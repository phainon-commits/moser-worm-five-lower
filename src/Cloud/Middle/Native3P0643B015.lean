import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0643B015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 5, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR00RRL : native3View.lookup (643,4101,17,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,17,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR00RRR : native3View.lookup (643,4101,18,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,18,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (643,4101,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (643,4101,19,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,19,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,222838489188895868),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (643,4101,20,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,20,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨9592847771317248,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9321619723007232,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17660831136833536,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17887332731483392,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17594962675286528,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (643,4101,21,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,21,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (643,4101,22,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4101,22,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (643,4101,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (643,4103,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (643,4103,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (643,4103,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (643,4103,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (643,4103,3,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,3,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 4, 10, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (643,4103,4,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,4,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (2,0) .done .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (643,4103,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (643,4103,5,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,5,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (643,4103,6,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,6,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (643,4103,7,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,7,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (643,4103,8,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,8,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (643,4103,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (643,4103,9,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,9,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (643,4103,10,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,10,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (643,4103,11,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,11,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (643,4103,12,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,12,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (643,4103,13,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,13,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (643,4103,14,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,14,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (643,4103,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done))

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (643,4103,15,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,15,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (643,4103,16,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,16,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (643,4103,17,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,17,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (643,4103,18,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,18,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 9, 3, 5, 4, 10, 11]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (643,4103,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (643,4103,19,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,19,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (643,4103,20,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,20,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (643,4103,21,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,21,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (643,4103,22,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,22,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (643,4103,23,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4103,23,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (643,4103,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (643,4109,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4109,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨20965707555046656,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨33701365955750144,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17357308906206976,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33211620924160,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨20965707555046656,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨33701365955750144,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17357308906206976,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33211620924160,[0, 2, 1, 4]⟩,.terminal⟩] .done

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

theorem source_R08 : hybridView.lookup (643,4109,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done))

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (643,4109,6,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4109,6,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨20965707555046656,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨33701365955750144,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17357308906206976,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33211620924160,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,222838489188895868),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (643,4109,7,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4109,7,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (643,4109,8,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4109,8,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨20965707555046656,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨33701365955750144,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17357308906206976,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨33211620924160,[0, 2, 1, 4]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (643,4109,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (643,4115,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR10LLR : native3View.lookup (643,4115,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (643,4115,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (643,4115,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (643,4115,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11RLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (643,4115,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 10, 11]⟩,(.rotate 2 .terminal)⟩] (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨32976597205295872,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16848567625249280,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨20130439843564032,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2101989363818752,[2, 1, 3, 8, 4, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (643,4115,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,0),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (643,4115,5,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,5,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (643,4115,6,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,6,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (643,4115,7,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,7,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (643,4115,8,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4115,8,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨32976597205295872,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16848567625249280,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨20130439843564032,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2101989363818752,[2, 1, 3, 8, 4, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (643,4115,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (643,4118,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (643,4118,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (643,4118,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (643,4118,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR13RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 4, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,3) .done .done))

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (643,4118,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR14LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (643,4118,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (643,4118,5,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,5,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (643,4118,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (643,4118,7,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,7,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (643,4118,8,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,8,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (643,4118,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (643,4118,10,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,10,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RRR : native3View.lookup (643,4118,11,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,11,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (643,4118,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (643,4118,12,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,12,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (643,4118,13,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,13,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (643,4118,14,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,14,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (643,4118,15,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,4118,15,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR15RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,1) (.branch (1,3) (.branch (1,0) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (643,4118,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0643B015
