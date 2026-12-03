import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨4166043554394880,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨19434104941922816,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12506579845903360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨35950865695706880,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-538180155470775,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (513,2982,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-2152720621883098,-951036302238903),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (513,3118,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (513,3159,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,57772941641565597),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(57772941641565597,58362461454234633),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-5381801554707744),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done .done) .done)

theorem geometryR03RRRLL : EfficientHigh.check ruleR03RRRLL boxR03RRRLL = true := by decide +kernel

theorem areaR03RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLL boxR03RRRLL).symm.trans geometryR03RRRLL) hit

def boxR03RRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRRLR : EfficientHigh.check ruleR03RRRLR boxR03RRRLR = true := by decide +kernel

theorem areaR03RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLR boxR03RRRLR).symm.trans geometryR03RRRLR) hit

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRL 4 hit with left | right
  · exact areaR03RRRLL p w left
  · exact areaR03RRRLR p w right

def boxR03RRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 2 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (513,3159,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (513,3217,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,4863538454519552),(-9518938776799475,-8839014578456656),(-2630032286518153,-2152720621883098),(-10878787173485114,-10198862975142295),(-3229080932824647,-2385757763305517),(-3739583090885509,-3399620991714099),(-538180155470775,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (513,3288,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06LL : Box := [(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (513,3360,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,57772941641565597),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(57772941641565597,58362461454234633),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRL : Box := [(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRLL : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRLLL : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRLLLL : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLLLL : EfficientHigh.check ruleR07RRLLLL boxR07RRLLLL = true := by decide +kernel

theorem areaR07RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLLL boxR07RRLLLL).symm.trans geometryR07RRLLLL) hit

def boxR07RRLLLR : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR07RRLLLR : EfficientHigh.check ruleR07RRLLLR boxR07RRLLLR = true := by decide +kernel

theorem areaR07RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLLR boxR07RRLLLR).symm.trans geometryR07RRLLLR) hit

theorem areaR07RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLLL 2 hit with left | right
  · exact areaR07RRLLLL p w left
  · exact areaR07RRLLLR p w right

def boxR07RRLLR : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR07RRLLR : EfficientHigh.check ruleR07RRLLR boxR07RRLLR = true := by decide +kernel

theorem areaR07RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLLR boxR07RRLLR).symm.trans geometryR07RRLLR) hit

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLL 4 hit with left | right
  · exact areaR07RRLLL p w left
  · exact areaR07RRLLR p w right

def boxR07RRLR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)) .done))

theorem geometryR07RRLR : EfficientHigh.check ruleR07RRLR boxR07RRLR = true := by decide +kernel

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLR boxR07RRLR).symm.trans geometryR07RRLR) hit

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 1 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-538180155470775,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (513,3360,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLLL : EfficientHigh.check ruleR08RRLLLL boxR08RRLLLL = true := by decide +kernel

theorem areaR08RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLLL boxR08RRLLLL).symm.trans geometryR08RRLLLL) hit

def boxR08RRLLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLLR : EfficientHigh.check ruleR08RRLLLR boxR08RRLLLR = true := by decide +kernel

theorem areaR08RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLLR boxR08RRLLLR).symm.trans geometryR08RRLLLR) hit

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLL 2 hit with left | right
  · exact areaR08RRLLLL p w left
  · exact areaR08RRLLLR p w right

def boxR08RRLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR08RRLLR : EfficientHigh.check ruleR08RRLLR boxR08RRLLR = true := by decide +kernel

theorem areaR08RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLR boxR08RRLLR).symm.trans geometryR08RRLLR) hit

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLL 4 hit with left | right
  · exact areaR08RRLLL p w left
  · exact areaR08RRLLR p w right

def boxR08RRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRLRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRLL : EfficientHigh.check ruleR08RRLRLL boxR08RRLRLL = true := by decide +kernel

theorem areaR08RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLL boxR08RRLRLL).symm.trans geometryR08RRLRLL) hit

def boxR08RRLRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done .done)))

theorem geometryR08RRLRLR : EfficientHigh.check ruleR08RRLRLR boxR08RRLRLR = true := by decide +kernel

theorem areaR08RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLR boxR08RRLRLR).symm.trans geometryR08RRLRLR) hit

theorem areaR08RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRL 2 hit with left | right
  · exact areaR08RRLRLL p w left
  · exact areaR08RRLRLR p w right

def boxR08RRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR08RRLRR : EfficientHigh.check ruleR08RRLRR boxR08RRLRR = true := by decide +kernel

theorem areaR08RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRR boxR08RRLRR).symm.trans geometryR08RRLRR) hit

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLR 4 hit with left | right
  · exact areaR08RRLRL p w left
  · exact areaR08RRLRR p w right

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 1 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-538180155470775,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (513,3360,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨25548737557497088,[2, 1, 8, 4, 0, 9]⟩,.terminal⟩,⟨⟨23341710439075072,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨23167146041355776,[2, 1, 3, 4, 0, 9]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (513,3364,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨17238743006495232,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨10615974936368128,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38322576788896512,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5880299306168064,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-538180155470775,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (513,3371,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-10878787173485114,-10198862975142295),(-2152720621883098,-1614540466412324),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def boxR11L : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-10878787173485114,-10198862975142295),(-2152720621883098,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def boxR11LL : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3316048946263331),(-10878787173485114,-10198862975142295),(-2152720621883098,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def boxR11LLL : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3316048946263331),(-10878787173485114,-10198862975142295),(-2152720621883098,-2018175583015405),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit

def boxR11LLR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3316048946263331),(-10878787173485114,-10198862975142295),(-2018175583015405,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2152720621883098,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def boxR11LRL : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2152720621883098,-2018175583015405),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def boxR11LRLL : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2152720621883098,-2018175583015405),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(-134545038867694,0)]

def ruleR11LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLL : EfficientHigh.check ruleR11LRLL boxR11LRLL = true := by decide +kernel

theorem areaR11LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLL boxR11LRLL).symm.trans geometryR11LRLL) hit

def boxR11LRLR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2152720621883098,-2018175583015405),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-134545038867694,0)]

def ruleR11LRLR : FullHigh.Rule := .corner [⟨⟨30828003677854720,[0, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨41229590360073216,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLR : EfficientHigh.check ruleR11LRLR boxR11LRLR = true := by decide +kernel

theorem areaR11LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLR boxR11LRLR).symm.trans geometryR11LRLR) hit

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRL 7 hit with left | right
  · exact areaR11LRLL p w left
  · exact areaR11LRLR p w right

def boxR11LRR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2018175583015405,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def boxR11LRRL : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2018175583015405,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(-134545038867694,0)]

def ruleR11LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11LRRL : EfficientHigh.check ruleR11LRRL boxR11LRRL = true := by decide +kernel

theorem areaR11LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRL boxR11LRRL).symm.trans geometryR11LRRL) hit

def boxR11LRRR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2018175583015405,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-134545038867694,0)]

def boxR11LRRRL : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2018175583015405,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-134545038867694,-67272519433847)]

def ruleR11LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11LRRRL : EfficientHigh.check ruleR11LRRRL boxR11LRRRL = true := by decide +kernel

theorem areaR11LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRL boxR11LRRRL).symm.trans geometryR11LRRRL) hit

def boxR11LRRRR : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3316048946263331,3537118876014220),(-10878787173485114,-10198862975142295),(-2018175583015405,-1883630544147711),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-67272519433847,0)]

def ruleR11LRRRR : FullHigh.Rule := .corner [⟨⟨30717665313097984,[0, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨41339928724829952,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11LRRRR : EfficientHigh.check ruleR11LRRRR boxR11LRRRR = true := by decide +kernel

theorem areaR11LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRR boxR11LRRRR).symm.trans geometryR11LRRRR) hit

theorem areaR11LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRR 8 hit with left | right
  · exact areaR11LRRRL p w left
  · exact areaR11LRRRR p w right

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRR 7 hit with left | right
  · exact areaR11LRRL p w left
  · exact areaR11LRRR p w right

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 4 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(59836260985907224,60131020892241743),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-10878787173485114,-10198862975142295),(-1883630544147711,-1614540466412324),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-134545038867694,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (513,3380,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-2152720621883098,-1614540466412324),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

def boxR12L : Box := [(59541501079572706,59836260985907224),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-2152720621883098,-1614540466412324),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-2152720621883098,-1614540466412324),(-10878787173485114,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

def boxR12RL : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-2152720621883098,-1614540466412324),(-10878787173485114,-10538825074313705),(-3229080932824647,-2152720621883098),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(59836260985907224,60131020892241743),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-9858900875970885,-9518938776799475),(-2152720621883098,-1614540466412324),(-10538825074313705,-10198862975142295),(-3229080932824647,-2152720621883098),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (513,3435,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-10198862975142295,-9518938776799475),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨12571214644320768,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨9294512277705984,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨36392966649004544,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13798900466896640,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (513,3435,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RL : Box := [(57772941641565597,58362461454234633),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR14RRLLLL : EfficientHigh.check ruleR14RRLLLL boxR14RRLLLL = true := by decide +kernel

theorem areaR14RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLLL boxR14RRLLLL).symm.trans geometryR14RRLLLL) hit

def boxR14RRLLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLLRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRLLLRL : EfficientHigh.check ruleR14RRLLLRL boxR14RRLLLRL = true := by decide +kernel

theorem areaR14RRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLLRL boxR14RRLLLRL).symm.trans geometryR14RRLLLRL) hit

def boxR14RRLLLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLLRRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLLLRRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR14RRLLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14RRLLLRRLL : EfficientHigh.check ruleR14RRLLLRRLL boxR14RRLLLRRLL = true := by decide +kernel

theorem areaR14RRLLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLLRRLL boxR14RRLLLRRLL).symm.trans geometryR14RRLLLRRLL) hit

def boxR14RRLLLRRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RRLLLRRLR : EfficientHigh.check ruleR14RRLLLRRLR boxR14RRLLLRRLR = true := by decide +kernel

theorem areaR14RRLLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLLRRLR boxR14RRLLLRRLR).symm.trans geometryR14RRLLLRRLR) hit

theorem areaR14RRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLLRRL 7 hit with left | right
  · exact areaR14RRLLLRRLL p w left
  · exact areaR14RRLLLRRLR p w right

def boxR14RRLLLRRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRLLLRRR : EfficientHigh.check ruleR14RRLLLRRR boxR14RRLLLRRR = true := by decide +kernel

theorem areaR14RRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLLRRR boxR14RRLLLRRR).symm.trans geometryR14RRLLLRRR) hit

theorem areaR14RRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLLRR 5 hit with left | right
  · exact areaR14RRLLLRRL p w left
  · exact areaR14RRLLLRRR p w right

theorem areaR14RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLLR 3 hit with left | right
  · exact areaR14RRLLLRL p w left
  · exact areaR14RRLLLRR p w right

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLL 2 hit with left | right
  · exact areaR14RRLLLL p w left
  · exact areaR14RRLLLR p w right

def boxR14RRLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)))

theorem geometryR14RRLLR : EfficientHigh.check ruleR14RRLLR boxR14RRLLR = true := by decide +kernel

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLR boxR14RRLLR).symm.trans geometryR14RRLLR) hit

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 4 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLRLL : EfficientHigh.check ruleR14RRLRLL boxR14RRLRLL = true := by decide +kernel

theorem areaR14RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRLL boxR14RRLRLL).symm.trans geometryR14RRLRLL) hit

def boxR14RRLRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRLRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRLRLLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR14RRLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14RRLRLRLLL : EfficientHigh.check ruleR14RRLRLRLLL boxR14RRLRLRLLL = true := by decide +kernel

theorem areaR14RRLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRLRLLL boxR14RRLRLRLLL).symm.trans geometryR14RRLRLRLLL) hit

def boxR14RRLRLRLLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRLRLLR : FullHigh.Rule := .corner [⟨⟨33084547931229952,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨38973046106697984,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR14RRLRLRLLR : EfficientHigh.check ruleR14RRLRLRLLR boxR14RRLRLRLLR = true := by decide +kernel

theorem areaR14RRLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRLRLLR boxR14RRLRLRLLR).symm.trans geometryR14RRLRLRLLR) hit

theorem areaR14RRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRLRLL 7 hit with left | right
  · exact areaR14RRLRLRLLL p w left
  · exact areaR14RRLRLRLLR p w right

def boxR14RRLRLRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-807270233206162),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRLRLRLR : EfficientHigh.check ruleR14RRLRLRLR boxR14RRLRLRLR = true := by decide +kernel

theorem areaR14RRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRLRLR boxR14RRLRLRLR).symm.trans geometryR14RRLRLRLR) hit

theorem areaR14RRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRLRL 5 hit with left | right
  · exact areaR14RRLRLRLL p w left
  · exact areaR14RRLRLRLR p w right

def boxR14RRLRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRLRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RRLRLRRL : EfficientHigh.check ruleR14RRLRLRRL boxR14RRLRLRRL = true := by decide +kernel

theorem areaR14RRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRLRRL boxR14RRLRLRRL).symm.trans geometryR14RRLRLRRL) hit

def boxR14RRLRLRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,-807270233206162),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRLRLRRR : EfficientHigh.check ruleR14RRLRLRRR boxR14RRLRLRRR = true := by decide +kernel

theorem areaR14RRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRLRRR boxR14RRLRLRRR).symm.trans geometryR14RRLRLRRR) hit

theorem areaR14RRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRLRR 5 hit with left | right
  · exact areaR14RRLRLRRL p w left
  · exact areaR14RRLRLRRR p w right

theorem areaR14RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRLR 3 hit with left | right
  · exact areaR14RRLRLRL p w left
  · exact areaR14RRLRLRR p w right

theorem areaR14RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRL 2 hit with left | right
  · exact areaR14RRLRLL p w left
  · exact areaR14RRLRLR p w right

def boxR14RRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLRRL : EfficientHigh.check ruleR14RRLRRL boxR14RRLRRL = true := by decide +kernel

theorem areaR14RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRL boxR14RRLRRL).symm.trans geometryR14RRLRRL) hit

def boxR14RRLRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRLRRRL : EfficientHigh.check ruleR14RRLRRRL boxR14RRLRRRL = true := by decide +kernel

theorem areaR14RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRL boxR14RRLRRRL).symm.trans geometryR14RRLRRRL) hit

def boxR14RRLRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRLRRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-807270233206162,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RRLRRRRL : EfficientHigh.check ruleR14RRLRRRRL boxR14RRLRRRRL = true := by decide +kernel

theorem areaR14RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRRL boxR14RRLRRRRL).symm.trans geometryR14RRLRRRRL) hit

def boxR14RRLRRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRLRRRRR : EfficientHigh.check ruleR14RRLRRRRR boxR14RRLRRRRR = true := by decide +kernel

theorem areaR14RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRRR boxR14RRLRRRRR).symm.trans geometryR14RRLRRRRR) hit

theorem areaR14RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRRRR 5 hit with left | right
  · exact areaR14RRLRRRRL p w left
  · exact areaR14RRLRRRRR p w right

theorem areaR14RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRRR 3 hit with left | right
  · exact areaR14RRLRRRL p w left
  · exact areaR14RRLRRRR p w right

theorem areaR14RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRR 2 hit with left | right
  · exact areaR14RRLRRL p w left
  · exact areaR14RRLRRR p w right

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLR 4 hit with left | right
  · exact areaR14RRLRL p w left
  · exact areaR14RRLRR p w right

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 1 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)))

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (513,3473,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-948909882638844),(-5439393586742557,-2719696793371279),(-2136370753795892,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (513,3864,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0513B001
