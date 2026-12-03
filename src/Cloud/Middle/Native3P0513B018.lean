import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR00LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨22544685719727872,[5, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19211408956803584,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨11146455599275520,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11144094728474880,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8010949033646080,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨22544685719727872,[5, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19211408956803584,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨11146455599275520,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11144094728474880,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8010949033646080,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (0,3) .done .done)))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,3467,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01LLL : native3View.lookup (513,3473,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3473,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01LLR : native3View.lookup (513,3473,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3473,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (513,3473,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3473,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (513,3473,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3473,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (513,3473,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 3, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,3477,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR03LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR03LLL : native3View.lookup (513,3477,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3477,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (513,3477,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3477,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR03LRL : native3View.lookup (513,3477,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3477,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,3477,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04LLL : native3View.lookup (513,3479,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3479,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (513,3479,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3479,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (513,3479,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3479,2,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨37551785334434048,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4844970183833600,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨9385653985077760,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1116856454817024,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1574196374501120,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14891012222642944,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2693119482621440,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,3479,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05LLL : native3View.lookup (513,3479,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3479,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (513,3479,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3479,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR05LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05LRL : native3View.lookup (513,3479,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3479,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR05LRR : native3View.lookup (513,3479,6,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3479,6,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨37551785334434048,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4844970183833600,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨9385653985077760,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1116856454817024,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1574196374501120,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14891012222642944,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2693119482621440,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,3479,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨27435830570159616,[6, 2, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44621763467768320,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR06LRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR06LRL : native3View.lookup (513,3504,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3504,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR06LRR : native3View.lookup (513,3504,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3504,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,3504,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨27435830570159616,[6, 2, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44621763467768320,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR07LRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR07LRL : native3View.lookup (513,3504,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3504,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (513,3504,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3504,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,3504,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨23973585509479680,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨48084008528448256,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08LRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR08LRL : native3View.lookup (513,3505,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3505,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,3505,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR09LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨23973585509479680,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨48084008528448256,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR09LRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR09LRL : native3View.lookup (513,3505,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3505,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR09LRR : native3View.lookup (513,3505,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3505,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,3505,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]

def boxR10LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]

def boxR10LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨8179059049404416,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14385382694386432,[12, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨44886652210710528,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨4606500083426560,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-1076360310941549,-538180155470775)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,3511,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR11LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR11LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-9178976677628066),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

theorem exactR11LLL : native3View.lookup (513,3512,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9178976677628066,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨10072006366361088,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨44621763467768576,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17363824203798272,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR11LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

theorem exactR11LRL : native3View.lookup (513,3512,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9178976677628066,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨10072006366361088,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨44621763467768576,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17363824203798272,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR11RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,2652839157010665),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR11RLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,2652839157010665),(-9518938776799475,-9178976677628066),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

theorem exactR11RLL : native3View.lookup (513,3512,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,2652839157010665),(-9178976677628066,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨10072006366361088,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨44621763467768576,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17363824203798272,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR11RRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

theorem exactR11RRL : native3View.lookup (513,3512,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9178976677628066,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨10072006366361088,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨44621763467768576,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨17363824203798272,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,3512,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

theorem exactR12LLL : native3View.lookup (513,3512,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3059658892542689,-2719696793371279),(-538180155470775,0)]

theorem exactR12LLR : native3View.lookup (513,3512,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

theorem exactR12LRL : native3View.lookup (513,3512,6,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,6,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3059658892542689,-2719696793371279),(-538180155470775,0)]

theorem exactR12LRR : native3View.lookup (513,3512,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,2652839157010665),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12RRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

theorem exactR12RRL : native3View.lookup (513,3512,8,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,8,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3059658892542689,-2719696793371279),(-538180155470775,0)]

theorem exactR12RRR : native3View.lookup (513,3512,9,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3512,9,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,3512,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR13L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR13LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR13LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3739583090885509),(-538180155470775,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3739583090885509,-3399620991714099),(-538180155470775,0)]

theorem exactR13LRR : native3View.lookup (513,3513,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3513,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR13RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,2652839157010665),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR13RRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-4079545190056918,-3739583090885509),(-538180155470775,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-4305441243766195,-3767261088295421),(-3739583090885509,-3399620991714099),(-538180155470775,0)]

theorem exactR13RRR : native3View.lookup (513,3513,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3513,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,3513,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-4079545190056918,-3739583090885509),(-538180155470775,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3739583090885509,-3399620991714099),(-538180155470775,0)]

theorem exactR14LRR : native3View.lookup (513,3513,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3513,2,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,3513,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,2652839157010665),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-3059658892542689),(-538180155470775,0)]

theorem exactR15LRL : native3View.lookup (513,3513,7,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3513,7,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3059658892542689,-2719696793371279),(-538180155470775,0)]

theorem exactR15LRR : native3View.lookup (513,3513,8,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3513,8,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,2652839157010665),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(2652839157010665,3537118876014220),(-9518938776799475,-9178976677628066),(-2690900777353873,-2152720621883098),(-11218749272656524,-10878787173485114),(-3767261088295421,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,3513,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B018
