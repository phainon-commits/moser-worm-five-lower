import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-3403193697298491,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-3403193697298491,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-3403193697298491,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (513,4211,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(57772941641565597,58362461454234633),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RRLL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := by decide +kernel

theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit

def boxR01RRLR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))))

theorem geometryR01RRLR : EfficientHigh.check ruleR01RRLR boxR01RRLR = true := by decide +kernel

theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLR boxR01RRLR).symm.trans geometryR01RRLR) hit

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 2 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right

def boxR01RRR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (513,4211,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨18943563314424832,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10482494402297088,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42631536321206016,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨36049167268172544,[9, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨36008426769755392,[2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (513,4212,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨18943563314424832,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10482494402297088,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42631536321206016,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨18943563314424832,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10482494402297088,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42631536321206016,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]

def boxR03RRLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]

def ruleR03RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03RRLL : EfficientHigh.check ruleR03RRLL boxR03RRLL = true := by decide +kernel

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLL boxR03RRLL).symm.trans geometryR03RRLL) hit

def boxR03RRLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]

def ruleR03RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLR : EfficientHigh.check ruleR03RRLR boxR03RRLR = true := by decide +kernel

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLR boxR03RRLR).symm.trans geometryR03RRLR) hit

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 2 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨18943563314424832,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10482494402297088,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨42631536321206016,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (513,4212,11,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(57772941641565597,58362461454234633),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRLL : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := by decide +kernel

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit

def boxR04RRLR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := by decide +kernel

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 2 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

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

theorem source_R04 : stationaryView.lookup (513,4213,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,57772941641565597),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RL : Box := [(57772941641565597,58362461454234633),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RRLL : EfficientHigh.check ruleR05RRLL boxR05RRLL = true := by decide +kernel

theorem areaR05RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLL boxR05RRLL).symm.trans geometryR05RRLL) hit

def boxR05RRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))))

theorem geometryR05RRLR : EfficientHigh.check ruleR05RRLR boxR05RRLR = true := by decide +kernel

theorem areaR05RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRLR boxR05RRLR).symm.trans geometryR05RRLR) hit

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRL 2 hit with left | right
  · exact areaR05RRLL p w left
  · exact areaR05RRLR p w right

def boxR05RRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (513,4213,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(57772941641565597,58362461454234633),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRLL : EfficientHigh.check ruleR06RRLL boxR06RRLL = true := by decide +kernel

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLL boxR06RRLL).symm.trans geometryR06RRLL) hit

def boxR06RRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLRL : EfficientHigh.check ruleR06RRLRL boxR06RRLRL = true := by decide +kernel

theorem areaR06RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRL boxR06RRLRL).symm.trans geometryR06RRLRL) hit

def boxR06RRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRLRRLL : EfficientHigh.check ruleR06RRLRRLL boxR06RRLRRLL = true := by decide +kernel

theorem areaR06RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLL boxR06RRLRRLL).symm.trans geometryR06RRLRRLL) hit

def boxR06RRLRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLRRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLRRLRL : EfficientHigh.check ruleR06RRLRRLRL boxR06RRLRRLRL = true := by decide +kernel

theorem areaR06RRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLRL boxR06RRLRRLRL).symm.trans geometryR06RRLRRLRL) hit

def boxR06RRLRRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLRRLRR : EfficientHigh.check ruleR06RRLRRLRR boxR06RRLRRLRR = true := by decide +kernel

theorem areaR06RRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRLRR boxR06RRLRRLRR).symm.trans geometryR06RRLRRLRR) hit

theorem areaR06RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRLR 6 hit with left | right
  · exact areaR06RRLRRLRL p w left
  · exact areaR06RRLRRLRR p w right

theorem areaR06RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRL 7 hit with left | right
  · exact areaR06RRLRRLL p w left
  · exact areaR06RRLRRLR p w right

def boxR06RRLRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 5, 12, 0]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLRRRL : EfficientHigh.check ruleR06RRLRRRL boxR06RRLRRRL = true := by decide +kernel

theorem areaR06RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRL boxR06RRLRRRL).symm.trans geometryR06RRLRRRL) hit

def boxR06RRLRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLRRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLRRRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR06RRLRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLRRRRLL : EfficientHigh.check ruleR06RRLRRRRLL boxR06RRLRRRRLL = true := by decide +kernel

theorem areaR06RRLRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRRLL boxR06RRLRRRRLL).symm.trans geometryR06RRLRRRRLL) hit

def boxR06RRLRRRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RRLRRRRLRL : Box := [(58362461454234633,58657221360569151),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRLRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLRRRRLRL : EfficientHigh.check ruleR06RRLRRRRLRL boxR06RRLRRRRLRL = true := by decide +kernel

theorem areaR06RRLRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRRLRL boxR06RRLRRRRLRL).symm.trans geometryR06RRLRRRRLRL) hit

def boxR06RRLRRRRLRR : Box := [(58657221360569151,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RRLRRRRLRRL : Box := [(58657221360569151,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-672725194338469),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRLRRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLRRRRLRRL : EfficientHigh.check ruleR06RRLRRRRLRRL boxR06RRLRRRRLRRL = true := by decide +kernel

theorem areaR06RRLRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRRLRRL boxR06RRLRRRRLRRL).symm.trans geometryR06RRLRRRRLRRL) hit

def boxR06RRLRRRRLRRR : Box := [(58657221360569151,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-672725194338469,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RRLRRRRLRRRL : Box := [(58657221360569151,58951981266903670),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-672725194338469,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RRLRRRRLRRRLL : Box := [(58657221360569151,58951981266903670),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-672725194338469,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRLRRRRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRLRRRRLRRRLL : EfficientHigh.check ruleR06RRLRRRRLRRRLL boxR06RRLRRRRLRRRLL = true := by decide +kernel

theorem areaR06RRLRRRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRRLRRRLL boxR06RRLRRRRLRRRLL).symm.trans geometryR06RRLRRRRLRRRLL) hit

def boxR06RRLRRRRLRRRLR : Box := [(58657221360569151,58951981266903670),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-672725194338469,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRLRRRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLRRRRLRRRLR : EfficientHigh.check ruleR06RRLRRRRLRRRLR boxR06RRLRRRRLRRRLR = true := by decide +kernel

theorem areaR06RRLRRRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRRLRRRLR boxR06RRLRRRRLRRRLR).symm.trans geometryR06RRLRRRRLRRRLR) hit

theorem areaR06RRLRRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRRRLRRRL 2 hit with left | right
  · exact areaR06RRLRRRRLRRRLL p w left
  · exact areaR06RRLRRRRLRRRLR p w right

def boxR06RRLRRRRLRRRR : Box := [(58657221360569151,58951981266903670),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-672725194338469,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRLRRRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RRLRRRRLRRRR : EfficientHigh.check ruleR06RRLRRRRLRRRR boxR06RRLRRRRLRRRR = true := by decide +kernel

theorem areaR06RRLRRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRRLRRRR boxR06RRLRRRRLRRRR).symm.trans geometryR06RRLRRRRLRRRR) hit

theorem areaR06RRLRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRRRLRRR 1 hit with left | right
  · exact areaR06RRLRRRRLRRRL p w left
  · exact areaR06RRLRRRRLRRRR p w right

theorem areaR06RRLRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRRRLRR 4 hit with left | right
  · exact areaR06RRLRRRRLRRL p w left
  · exact areaR06RRLRRRRLRRR p w right

theorem areaR06RRLRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRRRLR 0 hit with left | right
  · exact areaR06RRLRRRRLRL p w left
  · exact areaR06RRLRRRRLRR p w right

theorem areaR06RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRRRL 8 hit with left | right
  · exact areaR06RRLRRRRLL p w left
  · exact areaR06RRLRRRRLR p w right

def boxR06RRLRRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLRRRRR : EfficientHigh.check ruleR06RRLRRRRR boxR06RRLRRRRR = true := by decide +kernel

theorem areaR06RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLRRRRR boxR06RRLRRRRR).symm.trans geometryR06RRLRRRRR) hit

theorem areaR06RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRRR 6 hit with left | right
  · exact areaR06RRLRRRRL p w left
  · exact areaR06RRLRRRRR p w right

theorem areaR06RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRRR 7 hit with left | right
  · exact areaR06RRLRRRL p w left
  · exact areaR06RRLRRRR p w right

theorem areaR06RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLRR 5 hit with left | right
  · exact areaR06RRLRRL p w left
  · exact areaR06RRLRRR p w right

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLR 4 hit with left | right
  · exact areaR06RRLRL p w left
  · exact areaR06RRLRR p w right

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 2 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRRRLL : EfficientHigh.check ruleR06RRRRLL boxR06RRRRLL = true := by decide +kernel

theorem areaR06RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLL boxR06RRRRLL).symm.trans geometryR06RRRRLL) hit

def boxR06RRRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRRLRL : EfficientHigh.check ruleR06RRRRLRL boxR06RRRRLRL = true := by decide +kernel

theorem areaR06RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLRL boxR06RRRRLRL).symm.trans geometryR06RRRRLRL) hit

def boxR06RRRRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRLRR : EfficientHigh.check ruleR06RRRRLRR boxR06RRRRLRR = true := by decide +kernel

theorem areaR06RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLRR boxR06RRRRLRR).symm.trans geometryR06RRRRLRR) hit

theorem areaR06RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRLR 6 hit with left | right
  · exact areaR06RRRRLRL p w left
  · exact areaR06RRRRLRR p w right

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRL 7 hit with left | right
  · exact areaR06RRRRLL p w left
  · exact areaR06RRRRLR p w right

def boxR06RRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRRRRL : EfficientHigh.check ruleR06RRRRRL boxR06RRRRRL = true := by decide +kernel

theorem areaR06RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRL boxR06RRRRRL).symm.trans geometryR06RRRRRL) hit

def boxR06RRRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRRRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR06RRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRRRRLL : EfficientHigh.check ruleR06RRRRRRLL boxR06RRRRRRLL = true := by decide +kernel

theorem areaR06RRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRLL boxR06RRRRRRLL).symm.trans geometryR06RRRRRRLL) hit

def boxR06RRRRRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RRRRRRLRL : Box := [(58362461454234633,58657221360569151),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRRRRLRL : EfficientHigh.check ruleR06RRRRRRLRL boxR06RRRRRRLRL = true := by decide +kernel

theorem areaR06RRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRLRL boxR06RRRRRRLRL).symm.trans geometryR06RRRRRRLRL) hit

def boxR06RRRRRRLRR : Box := [(58657221360569151,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RRRRRRLRRL : Box := [(58657221360569151,58951981266903670),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR06RRRRRRLRRLL : Box := [(58657221360569151,58951981266903670),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRRRRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRRRRLRRLL : EfficientHigh.check ruleR06RRRRRRLRRLL boxR06RRRRRRLRRLL = true := by decide +kernel

theorem areaR06RRRRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRLRRLL boxR06RRRRRRLRRLL).symm.trans geometryR06RRRRRRLRRLL) hit

def boxR06RRRRRRLRRLR : Box := [(58657221360569151,58951981266903670),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRRRRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRRRRLRRLR : EfficientHigh.check ruleR06RRRRRRLRRLR boxR06RRRRRRLRRLR = true := by decide +kernel

theorem areaR06RRRRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRLRRLR boxR06RRRRRRLRRLR).symm.trans geometryR06RRRRRRLRRLR) hit

theorem areaR06RRRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRRLRRL 2 hit with left | right
  · exact areaR06RRRRRRLRRLL p w left
  · exact areaR06RRRRRRLRRLR p w right

def boxR06RRRRRRLRRR : Box := [(58657221360569151,58951981266903670),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06RRRRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RRRRRRLRRR : EfficientHigh.check ruleR06RRRRRRLRRR boxR06RRRRRRLRRR = true := by decide +kernel

theorem areaR06RRRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRLRRR boxR06RRRRRRLRRR).symm.trans geometryR06RRRRRRLRRR) hit

theorem areaR06RRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRRLRR 1 hit with left | right
  · exact areaR06RRRRRRLRRL p w left
  · exact areaR06RRRRRRLRRR p w right

theorem areaR06RRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRRLR 0 hit with left | right
  · exact areaR06RRRRRRLRL p w left
  · exact areaR06RRRRRRLRR p w right

theorem areaR06RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRRL 8 hit with left | right
  · exact areaR06RRRRRRLL p w left
  · exact areaR06RRRRRRLR p w right

def boxR06RRRRRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRRR : EfficientHigh.check ruleR06RRRRRRR boxR06RRRRRRR = true := by decide +kernel

theorem areaR06RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRR boxR06RRRRRRR).symm.trans geometryR06RRRRRRR) hit

theorem areaR06RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRR 6 hit with left | right
  · exact areaR06RRRRRRL p w left
  · exact areaR06RRRRRRR p w right

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRR 7 hit with left | right
  · exact areaR06RRRRRL p w left
  · exact areaR06RRRRRR p w right

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 5 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 2 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (513,4213,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,57772941641565597),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(57772941641565597,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(57772941641565597,58362461454234633),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-4049817649492586,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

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

theorem source_R07 : stationaryView.lookup (513,4213,10,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (513,4214,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR09RRL : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR09RRLL : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRLL : EfficientHigh.check ruleR09RRLL boxR09RRLL = true := by decide +kernel

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLL boxR09RRLL).symm.trans geometryR09RRLL) hit

def boxR09RRLR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := by decide +kernel

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 2 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (513,4214,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR10RRLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR10RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RRLL : EfficientHigh.check ruleR10RRLL boxR10RRLL = true := by decide +kernel

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLL boxR10RRLL).symm.trans geometryR10RRLL) hit

def boxR10RRLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR10RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLR : EfficientHigh.check ruleR10RRLR boxR10RRLR = true := by decide +kernel

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLR boxR10RRLR).symm.trans geometryR10RRLR) hit

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 2 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (513,4214,9,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR11RRLL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := by decide +kernel

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit

def boxR11RRLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLR : EfficientHigh.check ruleR11RRLR boxR11RRLR = true := by decide +kernel

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLR boxR11RRLR).symm.trans geometryR11RRLR) hit

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 2 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (513,4214,10,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RRLL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RRLL : EfficientHigh.check ruleR12RRLL boxR12RRLL = true := by decide +kernel

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLL boxR12RRLL).symm.trans geometryR12RRLL) hit

def boxR12RRLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR12RRLRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR12RRLRL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLRL : EfficientHigh.check ruleR12RRLRL boxR12RRLRL = true := by decide +kernel

theorem areaR12RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRL boxR12RRLRL).symm.trans geometryR12RRLRL) hit

def boxR12RRLRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-538180155470775,0)]

def boxR12RRLRRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR12RRLRRL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLRRL : EfficientHigh.check ruleR12RRLRRL boxR12RRLRRL = true := by decide +kernel

theorem areaR12RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRL boxR12RRLRRL).symm.trans geometryR12RRLRRL) hit

def boxR12RRLRRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12RRLRRRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12RRLRRRLL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-807270233206162),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12RRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLRRRLL : EfficientHigh.check ruleR12RRLRRRLL boxR12RRLRRRLL = true := by decide +kernel

theorem areaR12RRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLL boxR12RRLRRRLL).symm.trans geometryR12RRLRRRLL) hit

def boxR12RRLRRRLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-807270233206162),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12RRLRRRLR : FullHigh.Rule := .corner [⟨⟨26244330078608384,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨45813263959319552,[1, 8, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR12RRLRRRLR : EfficientHigh.check ruleR12RRLRRRLR boxR12RRLRRRLR = true := by decide +kernel

theorem areaR12RRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRLR boxR12RRLRRRLR).symm.trans geometryR12RRLRRRLR) hit

theorem areaR12RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRRL 5 hit with left | right
  · exact areaR12RRLRRRLL p w left
  · exact areaR12RRLRRRLR p w right

def boxR12RRLRRRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-807270233206162,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12RRLRRRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLRRRR : EfficientHigh.check ruleR12RRLRRRR boxR12RRLRRRR = true := by decide +kernel

theorem areaR12RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLRRRR boxR12RRLRRRR).symm.trans geometryR12RRLRRRR) hit

theorem areaR12RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRRR 4 hit with left | right
  · exact areaR12RRLRRRL p w left
  · exact areaR12RRLRRRR p w right

theorem areaR12RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLRR 7 hit with left | right
  · exact areaR12RRLRRL p w left
  · exact areaR12RRLRRR p w right

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLR 8 hit with left | right
  · exact areaR12RRLRL p w left
  · exact areaR12RRLRR p w right

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 2 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (513,4214,12,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR13RRLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RRLL : EfficientHigh.check ruleR13RRLL boxR13RRLL = true := by decide +kernel

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLL boxR13RRLL).symm.trans geometryR13RRLL) hit

def boxR13RRLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,1) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done (.branch (0,3) .done .done))) .done) .done) .done))

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 2 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (513,4214,13,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RRLL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR14RRLL : EfficientHigh.check ruleR14RRLL boxR14RRLL = true := by decide +kernel

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLL boxR14RRLL).symm.trans geometryR14RRLL) hit

def boxR14RRLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR14RRLRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR14RRLRL : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLRL : EfficientHigh.check ruleR14RRLRL boxR14RRLRL = true := by decide +kernel

theorem areaR14RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRL boxR14RRLRL).symm.trans geometryR14RRLRL) hit

def boxR14RRLRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-538180155470775,0)]

def ruleR14RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done))

theorem geometryR14RRLRR : EfficientHigh.check ruleR14RRLRR boxR14RRLRR = true := by decide +kernel

theorem areaR14RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRR boxR14RRLRR).symm.trans geometryR14RRLRR) hit

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLR 8 hit with left | right
  · exact areaR14RRLRL p w left
  · exact areaR14RRLRR p w right

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 2 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨25430438959128320,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨32503017944367616,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14124137134432000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (513,4214,14,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,-269090077735388)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-269090077735388,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (513,4309,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0513B003
