import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B190
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00LLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR00LLL : native3View.lookup (513,9539,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9539,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨20112746821240320,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14399649182298368,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13281053467636992,[6, 2, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12494543666178304,[7, 1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11769600900573952,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR00LRL : native3View.lookup (513,9539,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9539,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨20112746821240320,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14399649182298368,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13281053467636992,[6, 2, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12494543666178304,[7, 1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11769600900573952,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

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

theorem source_R00 : hybridView.lookup (513,9539,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(62489100142917890,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR01L : Box := [(62489100142917890,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨12550955357750016,[0, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37921448584309760,[0, 6, 2, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨337126462705920,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21248063633162240,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,9540,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨12550955357750016,[0, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37921448584309760,[0, 6, 2, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨337126462705920,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21248063633162240,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR02RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR02RLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR02RLR : native3View.lookup (513,9540,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9540,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR02RRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR02RRR : native3View.lookup (513,9540,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9540,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (513,9540,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR03L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨12550955357750016,[0, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37921448584309760,[0, 6, 2, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨337126462705920,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21248063633162240,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR03RL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR03RLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR03RLL : native3View.lookup (513,9540,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9540,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR03RLR : native3View.lookup (513,9540,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9540,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (513,9540,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04L : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04LL : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04LLL : Box := [(61310060517579817,62489100142917890),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(61310060517579817,62489100142917890),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,9542,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨37022678831154944,[10, 1, 11, 3, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12876945619434496,[4, 0, 9, 2, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3263058939422464,[7, 1, 3, 4, 0, 6, 2]⟩,(.rotate 2 .terminal)⟩,⟨⟨15422661488097536,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3472249159818496,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨37022678831154944,[10, 1, 11, 3, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12876945619434496,[4, 0, 9, 2, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3263058939422464,[7, 1, 3, 4, 0, 6, 2]⟩,(.rotate 2 .terminal)⟩,⟨⟨15422661488097536,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3472249159818496,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,9543,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR06LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR06LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR06LRR : native3View.lookup (513,9546,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,0,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR06RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR06RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR06RRL : native3View.lookup (513,9546,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR06RRR : native3View.lookup (513,9546,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,2,0),boxR06RRR,exactR06RRR,hit⟩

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

theorem source_R06 : hybridView.lookup (513,9546,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR07LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,9546,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR08LLL : native3View.lookup (513,9546,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR08LLR : native3View.lookup (513,9546,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR08RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR08RLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR08RLL : native3View.lookup (513,9546,5,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,5,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR08RLR : native3View.lookup (513,9546,6,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,6,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (513,9546,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR09LRL : native3View.lookup (513,9546,7,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9546,7,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (0,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)) .done) .done)) .done)

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,9546,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨30939877530073856,[6, 2, 10, 1, 11, 3, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4297102890326016,[10, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23324433906349568,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3599279338009088,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9896900373169408,[3, 4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,9548,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11LLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (513,9550,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9550,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,9550,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LLL : native3View.lookup (513,9550,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9550,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LLR : native3View.lookup (513,9550,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9550,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LRL : native3View.lookup (513,9550,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9550,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12RLL : native3View.lookup (513,9550,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9550,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (513,9550,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9550,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,9550,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-1359848396685640,0),(-1076360310941549,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,9563,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,328952055469322472),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,9563,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR15LLR : native3View.lookup (513,9563,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9563,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,9563,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B190
