import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B092
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨9892103490418688,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6162014376561920,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3655592114355968,[10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26243031021889280,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨26104853034702080,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done)))) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR00RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR00RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨9892103490418688,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6162014376561920,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3655592114355968,[10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26243031021889280,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨26104853034702080,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR00RLR : native3View.lookup (513,7093,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7093,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨9892103490418688,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6162014376561920,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3655592114355968,[10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26243031021889280,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨26104853034702080,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done))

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

theorem source_R00 : hybridView.lookup (513,7093,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR01L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR01RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (513,7094,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR02L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR02LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR02LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR02LLL : native3View.lookup (513,7094,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7094,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR02LLR : native3View.lookup (513,7094,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7094,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR02RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR02RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR02RLL : native3View.lookup (513,7094,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7094,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR02RLR : native3View.lookup (513,7094,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7094,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (513,7094,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR03LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR03LLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR03LLL : native3View.lookup (513,7094,4,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7094,4,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR03RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR03RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR03RLL : native3View.lookup (513,7094,5,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7094,5,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR03RLR : native3View.lookup (513,7094,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7094,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,7094,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def boxR04L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨39474804215238144,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32582789822689792,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def boxR04RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def boxR04RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

theorem exactR04RLL : native3View.lookup (513,7096,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7096,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨39474804215238144,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32582789822689792,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨39474804215238144,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32582789822689792,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (513,7096,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def boxR05L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨39474804215238144,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32582789822689792,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def boxR05RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def boxR05RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨39474804215238144,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32582789822689792,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

theorem exactR05RLR : native3View.lookup (513,7096,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7096,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨39474804215238144,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32582789822689792,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,7096,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR06L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR06RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR06RLL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

theorem exactR06RLL : native3View.lookup (513,7100,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7100,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR06RRL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

theorem exactR06RRL : native3View.lookup (513,7100,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7100,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,7100,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR07L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR07LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR07LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

theorem exactR07LRL : native3View.lookup (513,7100,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7100,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,7100,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR08L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR08LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR08LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

theorem exactR08LLL : native3View.lookup (513,7100,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7100,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR08LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

theorem exactR08LRL : native3View.lookup (513,7100,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7100,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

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

def boxR08R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR08RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR08RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

theorem exactR08RLL : native3View.lookup (513,7100,5,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7100,5,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def boxR08RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

theorem exactR08RRL : native3View.lookup (513,7100,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7100,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,7100,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR09LLL : native3View.lookup (513,7104,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7104,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨24376714840719616,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨19343091954950912,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨9114805107428352,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨5140804071014656,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨14082178063814400,[4, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done .done)))

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR09RLL : native3View.lookup (513,7104,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7104,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨24376714840719616,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨19343091954950912,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨9114805107428352,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨5140804071014656,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨14082178063814400,[4, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (513,7104,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨39278996103151616,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32778597934776320,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR10RLL : native3View.lookup (513,7107,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7107,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨39278996103151616,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32778597934776320,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨39278996103151616,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32778597934776320,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,7107,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨39278996103151616,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32778597934776320,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨39278996103151616,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32778597934776320,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨39278996103151616,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32778597934776320,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,7107,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR12L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨6160257020494848,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7415609857755648,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27575552340742144,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6150549791396096,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2037530857776640,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22718094169762560,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR12RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨6160257020494848,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7415609857755648,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27575552340742144,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6150549791396096,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2037530857776640,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22718094169762560,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR12RRL : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨6160257020494848,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7415609857755648,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27575552340742144,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6150549791396096,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2037530857776640,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22718094169762560,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR12RRR : native3View.lookup (513,7128,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7128,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,7128,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR13L : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨3786558741514240,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33548382167409408,[12, 0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4120225177424640,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30602427951579648,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR13RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,3) .done .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨3786558741514240,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33548382167409408,[12, 0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4120225177424640,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30602427951579648,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,7137,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-4305441243766195,-3767261088295421),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨3786558741514240,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33548382167409408,[12, 0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4120225177424640,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30602427951579648,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR14RLL : Box := [(60131020892241743,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR14RLL : native3View.lookup (513,7137,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7137,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR14RLR : native3View.lookup (513,7137,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7137,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨3786558741514240,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33548382167409408,[12, 0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4120225177424640,[12, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30602427951579648,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,7137,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60131020892241743,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR15L : Box := [(60131020892241743,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(60131020892241743,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3767261088295421,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR15RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3767261088295421,-3498171010560034),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR15RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3767261088295421,-3498171010560034),(-5439393586742557,-5099431487571148),(-4305441243766195,-4036351166030808),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR15RLL : native3View.lookup (513,7139,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7139,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3767261088295421,-3498171010560034),(-5439393586742557,-5099431487571148),(-4036351166030808,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨60483945356839424,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨5948013514745856,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨5625635166342656,[8, 5, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3498171010560034,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,7139,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B092
