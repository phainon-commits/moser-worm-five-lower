import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR00L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR00RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR00RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (513,4197,5,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4197,5,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,4197,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR01L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR01RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR01RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR01RLL : native3View.lookup (513,4197,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4197,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (513,4197,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR02LRR : native3View.lookup (513,4197,7,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4197,7,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (513,4197,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR03LLL : native3View.lookup (513,4197,8,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4197,8,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR03LRL : native3View.lookup (513,4197,9,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4197,9,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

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

theorem source_R03 : hybridView.lookup (513,4197,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR04L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR04LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR04LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (513,4197,10,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4197,10,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR04LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,4197,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR05L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR05LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR05LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR05LLL : native3View.lookup (513,4197,11,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4197,11,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,4197,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06LL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06LRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR06LRR : native3View.lookup (513,4199,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4199,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR06RRR : native3View.lookup (513,4199,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4199,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (513,4199,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR07LL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR07LLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,4199,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR08RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR08RRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR08RRL : native3View.lookup (513,4200,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4200,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨31882677061199104,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19252272679923456,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9455965686038528,[12, 0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7976644336430848,[12, 0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨3490034274336000,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,4200,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR09LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,4200,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR10LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR10LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR10LRL : native3View.lookup (513,4200,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4200,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨31882677061199104,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19252272679923456,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9455965686038528,[12, 0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7976644336430848,[12, 0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨3490034274336000,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,4200,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR11L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,4200,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12L : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12LL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR12RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨29408761258990848,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19019001705463296,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨3210709497081856,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨19100443123866624,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨1318678452525312,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR12RRR : native3View.lookup (513,4201,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4201,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,4201,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR13L : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR13LL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR13RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR13RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨29408761258990848,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19019001705463296,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨3210709497081856,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨19100443123866624,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨1318678452525312,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR13RLR : native3View.lookup (513,4201,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4201,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,4201,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR14RRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR14RRL : native3View.lookup (513,4202,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4202,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR14RRR : native3View.lookup (513,4202,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4202,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,4202,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,4202,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B034
