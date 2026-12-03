import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3295005705034005),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (513,8485,9,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-3229080932824647,-2292533251018948),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (513,8529,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3767261088295421),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3767261088295421,-3498171010560034),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3498171010560034,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3498171010560034,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3498171010560034,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRRRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,335584153361849134),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3498171010560034,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RRRRL : EfficientHigh.check ruleR02RRRRL boxR02RRRRL = true := by decide +kernel

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRL boxR02RRRRL).symm.trans geometryR02RRRRL) hit

def boxR02RRRRR : Box := [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3498171010560034,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRRRRL : Box := [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3498171010560034,-3363625971692341),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RRRRRL : EfficientHigh.check ruleR02RRRRRL boxR02RRRRRL = true := by decide +kernel

theorem areaR02RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRL boxR02RRRRRL).symm.trans geometryR02RRRRRL) hit

def boxR02RRRRRR : Box := [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3363625971692341,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRRRRRL : Box := [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-3363625971692341,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RRRRRRL : EfficientHigh.check ruleR02RRRRRRL boxR02RRRRRRL = true := by decide +kernel

theorem areaR02RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRRL boxR02RRRRRRL).symm.trans geometryR02RRRRRRL) hit

def boxR02RRRRRRR : Box := [(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-3363625971692341,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRRRRRRL : Box := [(61310060517579817,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-3363625971692341,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRRRRRL : EfficientHigh.check ruleR02RRRRRRRL boxR02RRRRRRRL = true := by decide +kernel

theorem areaR02RRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRRRL boxR02RRRRRRRL).symm.trans geometryR02RRRRRRRL) hit

def boxR02RRRRRRRR : Box := [(63668139768255964,66026219018932111),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-3363625971692341,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02RRRRRRRR : EfficientHigh.check ruleR02RRRRRRRR boxR02RRRRRRRR = true := by decide +kernel

theorem areaR02RRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRRRRR boxR02RRRRRRRR).symm.trans geometryR02RRRRRRRR) hit

theorem areaR02RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRRRR 0 hit with left | right
  · exact areaR02RRRRRRRL p w left
  · exact areaR02RRRRRRRR p w right

theorem areaR02RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRRR 3 hit with left | right
  · exact areaR02RRRRRRL p w left
  · exact areaR02RRRRRRR p w right

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRR 4 hit with left | right
  · exact areaR02RRRRRL p w left
  · exact areaR02RRRRRR p w right

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 1 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 6 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (513,8554,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2591838879374289),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (513,8563,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨31720070782756864,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13149344482857472,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10611685720320512,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6397094028757504,[12, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4399492645205504,[12, 0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4327126832107008,[6, 2, 1, 3, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1452779545923072,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(61310060517579817,63668139768255964),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (513,8620,8,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63078619955586927,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨45647320896807936,[6, 2, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨26410273141120000,[6, 2, 10, 1, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (513,8641,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-1359848396685640,0),(-2421810699618486,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨41518921884816640,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨30538672153111296,[0, 2, 1, 3, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (513,8779,16,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨31149655348102400,[0, 9, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨17577168820524032,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨15773994325293056,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨7556775544008448,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (513,8951,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08LLL : Box := [(61310060517579817,61899580330248853),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨48668454658938880,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23389139378989056,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08LLRL : Box := [(61899580330248853,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,5747818173523107),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08LLRLL : Box := [(61899580330248853,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,5526748243772218),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRLL : EfficientHigh.check ruleR08LLRLL boxR08LLRLL = true := by decide +kernel

theorem areaR08LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLL boxR08LLRLL).symm.trans geometryR08LLRLL) hit

def boxR08LLRLR : Box := [(61899580330248853,62489100142917890),(336026293221350912,337794852659358022),(5526748243772218,5747818173523107),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08LLRLR : FullHigh.Rule := .corner [⟨⟨48668454658938880,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23389139378989056,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRLR : EfficientHigh.check ruleR08LLRLR boxR08LLRLR = true := by decide +kernel

theorem areaR08LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLR boxR08LLRLR).symm.trans geometryR08LLRLR) hit

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRL 2 hit with left | right
  · exact areaR08LLRLL p w left
  · exact areaR08LLRLR p w right

def boxR08LLRR : Box := [(61899580330248853,62489100142917890),(337794852659358022,339563412097365133),(5305678314021330,5747818173523107),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRR : EfficientHigh.check ruleR08LLRR boxR08LLRR = true := by decide +kernel

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRR boxR08LLRR).symm.trans geometryR08LLRR) hit

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLR 1 hit with left | right
  · exact areaR08LLRL p w left
  · exact areaR08LLRR p w right

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5747818173523107,6189958033024885),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨48668454658938880,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23389139378989056,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(6189958033024885,7074237752028440),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨48668454658938880,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23389139378989056,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (513,9159,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,6189958033024885),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09LLL : Box := [(61310060517579817,61899580330248853),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨43065963887007488,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28991630150920448,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit

def boxR09LLR : Box := [(61899580330248853,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,5747818173523107),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5747818173523107,6189958033024885),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨43065963887007488,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28991630150920448,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(6189958033024885,7074237752028440),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨43065963887007488,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28991630150920448,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (513,9166,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5747818173523107),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5747818173523107),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LLLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5747818173523107),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LLLL : EfficientHigh.check ruleR10LLLL boxR10LLLL = true := by decide +kernel

theorem areaR10LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLL boxR10LLLL).symm.trans geometryR10LLLL) hit

def boxR10LLLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5747818173523107),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LLLRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5526748243772218),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LLLRLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5526748243772218),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR10LLLRLL : FullHigh.Rule := .corner [⟨⟨26459501575282688,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24425245623206656,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12888408463231488,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6050381417340416,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2234056958866688,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) (.branch (0,0) .done .done) .done))) .done) .done))

theorem geometryR10LLLRLL : EfficientHigh.check ruleR10LLLRLL boxR10LLLRLL = true := by decide +kernel

theorem areaR10LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLRLL boxR10LLLRLL).symm.trans geometryR10LLLRLL) hit

def boxR10LLLRLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5526748243772218),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]

def ruleR10LLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LLLRLR : EfficientHigh.check ruleR10LLLRLR boxR10LLLRLR = true := by decide +kernel

theorem areaR10LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLRLR boxR10LLLRLR).symm.trans geometryR10LLLRLR) hit

theorem areaR10LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLLRL 8 hit with left | right
  · exact areaR10LLLRLL p w left
  · exact areaR10LLLRLR p w right

def boxR10LLLRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5526748243772218,5747818173523107),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LLLRR : FullHigh.Rule := .corner [⟨⟨26459501575282688,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24425245623206656,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12888408463231488,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6050381417340416,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2234056958866688,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLLRR : EfficientHigh.check ruleR10LLLRR boxR10LLLRR = true := by decide +kernel

theorem areaR10LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLRR boxR10LLLRR).symm.trans geometryR10LLLRR) hit

theorem areaR10LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLLR 2 hit with left | right
  · exact areaR10LLLRL p w left
  · exact areaR10LLLRR p w right

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLL 5 hit with left | right
  · exact areaR10LLLL p w left
  · exact areaR10LLLR p w right

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,5747818173523107),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨26459501575282688,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24425245623206656,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12888408463231488,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6050381417340416,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2234056958866688,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5747818173523107,6189958033024885),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨26459501575282688,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24425245623206656,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12888408463231488,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6050381417340416,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2234056958866688,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(6189958033024885,7074237752028440),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨26459501575282688,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24425245623206656,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12888408463231488,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6050381417340416,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2234056958866688,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (513,9393,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨3793642408893184,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨55195587564321024,[7, 1, 11, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨12741475802653952,[5, 0, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨326888262059776,[4, 0, 9, 2, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (513,9438,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 11, 3, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (513,9462,10,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨11898944307431168,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨60158649730496768,[0, 2, 7, 1, 11, 3, 5]⟩,.terminal⟩] (.branch (1,3) .done (.branch (1,0) (.branch (0,3) .done .done) .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨16038918794189312,[3, 4, 0, 6, 2, 7, 1]⟩,(.rotate 1 .terminal)⟩,⟨⟨21017256749681920,[0, 9, 2, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12781021094653440,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6073189418855680,[0, 2, 7, 1, 11, 3, 8, 5]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5618677277430272,[1, 11, 3, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10528530703117312,[1, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (513,9495,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨28922309355305728,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨22221987172046080,[0, 2, 7, 1, 11, 3, 5, 4]⟩,.terminal⟩,⟨⟨20913297510576128,[7, 1, 3, 5, 4, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (513,9539,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1139583643950426),(-1359848396685640,0),(-1784522889595915,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (513,9577,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0513B009
