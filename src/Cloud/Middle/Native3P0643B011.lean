import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0643B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨34356593756769536,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19035302035019776,[2, 1, 5, 4, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15036756139282432,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3628942106856192,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨34356593756769536,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19035302035019776,[2, 1, 5, 4, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15036756139282432,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3628942106856192,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 5, 10]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 5, 10, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (643,3756,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨34356593756769536,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19035302035019776,[2, 1, 5, 4, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15036756139282432,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3628942106856192,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨34356593756769536,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19035302035019776,[2, 1, 5, 4, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15036756139282432,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3628942106856192,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (643,3756,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3756,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-20397725950284588,-19037877553598949),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (643,3756,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3756,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (643,3756,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (643,3770,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (643,3770,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR02RRL : native3View.lookup (643,3770,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (643,3770,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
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

theorem source_R02 : hybridView.lookup (643,3770,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR03LRL : native3View.lookup (643,3770,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (643,3770,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR03RRL : native3View.lookup (643,3770,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (643,3770,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3770,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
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

theorem source_R03 : hybridView.lookup (643,3770,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04L : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04RL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-14958332363542032),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04RRL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-14958332363542032),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-4305441243766195,-3767261088295421),(-14958332363542032,-13598483966856393),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04RRR : native3View.lookup (643,3792,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3792,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (643,3792,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(0,2152720621883097)]

def boxR05L : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR05RLL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-14958332363542032),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (643,3792,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3792,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(0,2152720621883097)]

def boxR05RRL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-14958332363542032),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (643,3792,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3792,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (643,3792,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-12238635570170754),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done) .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-12238635570170754,-10878787173485114),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LRL : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-14958332363542032),(-4305441243766195,-3767261088295421),(-12238635570170754,-10878787173485114),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-14958332363542032,-13598483966856393),(-4305441243766195,-3767261088295421),(-12238635570170754,-10878787173485114),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (643,3792,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3792,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (643,3792,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(0,2152720621883097)]

def boxR07L : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (643,3792,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (643,3797,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3797,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (643,3797,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (643,3797,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3797,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (643,3797,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (643,3797,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3797,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (643,3797,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR11LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨13515931101442048,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18768729480546304,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5538072681708032,[4, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨948905154751744,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15180497986767360,[6, 2, 7, 1, 5, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11476248799423744,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4020817244084992,[6, 2, 12, 1, 5, 10, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2608391589203712,[6, 2, 12, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (643,3797,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LRL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (643,3804,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5, 4, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (643,3804,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (643,3804,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (643,3804,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (643,3804,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (643,3804,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,4,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (643,3804,5,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,5,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (643,3804,6,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,6,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (643,3804,7,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,7,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (643,3804,8,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,8,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (643,3804,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LRL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (643,3804,9,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,9,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (643,3804,10,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,10,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR14RRR : native3View.lookup (643,3804,11,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,11,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (643,3804,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR15LLL : native3View.lookup (643,3804,12,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,12,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR15LLR : native3View.lookup (643,3804,13,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,13,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (643,3804,14,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,14,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR15RLL : native3View.lookup (643,3804,15,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,15,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,222838489188895868),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR15RLR : native3View.lookup (643,3804,16,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,16,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (643,3804,17,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,17,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (643,3804,18,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(643,3804,18,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (643,3804,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0643B011
