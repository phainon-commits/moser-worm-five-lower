import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

theorem exactR00RLL : native3View.lookup (513,4361,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4361,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨21713206113322240,[9, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨17462406410014464,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨19558655432789248,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨9306161013677568,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4017165068124416,[5, 12, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

theorem exactR00RRL : native3View.lookup (513,4361,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4361,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨21713206113322240,[9, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨17462406410014464,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨19558655432789248,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨9306161013677568,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4017165068124416,[5, 12, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,3) .done .done))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,4361,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR01RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨21713206113322240,[9, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨17462406410014464,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨19558655432789248,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨9306161013677568,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4017165068124416,[5, 12, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (513,4361,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-10198862975142295),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR02LLL : native3View.lookup (513,4371,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4371,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10198862975142295,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR02LLR : native3View.lookup (513,4371,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4371,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-10198862975142295),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10198862975142295,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR02LRR : native3View.lookup (513,4371,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4371,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-10198862975142295),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR02RLL : native3View.lookup (513,4371,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4371,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10198862975142295,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (513,4371,4,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4371,4,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR02RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10878787173485114,-10198862975142295),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-10198862975142295,-9518938776799475),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨32761882597463040,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨22484866181813760,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10890795702550272,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5920049556100864,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done))))

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,4371,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨32761882597463040,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨22484866181813760,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10890795702550272,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5920049556100864,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,1) (.branch (1,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done) .done))))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨32761882597463040,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨22484866181813760,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10890795702550272,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5920049556100864,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) .done .done)))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,4371,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨37909751703193088,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨606738434414592,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1408345820051456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2795419012960256,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18522392482862080,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10814946584446464,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨37909751703193088,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨606738434414592,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1408345820051456,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2795419012960256,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18522392482862080,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10814946584446464,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,4373,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR05L : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR05LL : Box := [(63078619955586927,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63078619955586927,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR05LRL : Box := [(63078619955586927,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(63078619955586927,63668139768255964),(335142013502347357,336026293221350912),(4421398595017775,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR05RL : Box := [(63078619955586927,63668139768255964),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63078619955586927,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR05RRL : Box := [(63078619955586927,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR05RRL : native3View.lookup (513,4390,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4390,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(63078619955586927,63668139768255964),(335142013502347357,336026293221350912),(4421398595017775,5305678314021330),(-8159090380113836,-7479166181771017),(-3229080932824647,-2959990855089260),(-10878787173485114,-10198862975142295),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,4390,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR06L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR06LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR06LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR06LLL : native3View.lookup (513,4391,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4391,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR06LLR : native3View.lookup (513,4391,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4391,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR06LRL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR06LRL : native3View.lookup (513,4391,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4391,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR06LRR : native3View.lookup (513,4391,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4391,3,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06RLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR06RLL : native3View.lookup (513,4391,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4391,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR06RRL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR06RRL : native3View.lookup (513,4391,5,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4391,5,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,4391,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR07L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR07LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR07RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR07RRL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR07RRL : native3View.lookup (513,4391,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4391,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-8159090380113836,-7819128280942427),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,4391,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR08L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR08LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR08LLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR08LLL : native3View.lookup (513,4392,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4392,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR08LLR : native3View.lookup (513,4392,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4392,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR08LRL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR08LRL : native3View.lookup (513,4392,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4392,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR08LRR : native3View.lookup (513,4392,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4392,3,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR08RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR08RLL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,4421398595017775),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR08RLL : native3View.lookup (513,4392,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4392,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(4421398595017775,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR08RRL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR08RRL : native3View.lookup (513,4392,5,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4392,5,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-10198862975142295,-9518938776799475),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,4392,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR09L : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def boxR09LL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR09RL : Box := [(63078619955586927,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR09RRL : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,4421398595017775),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR09RRL : native3View.lookup (513,4392,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4392,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(63078619955586927,63668139768255964),(336910572940354467,337794852659358022),(4421398595017775,5305678314021330),(-7819128280942427,-7479166181771017),(-3229080932824647,-2959990855089260),(-9518938776799475,-8839014578456656),(-4574531321501583,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,4392,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10RL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-10198862975142295),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR10RRL : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR10RRL : native3View.lookup (513,4395,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR10RRR : native3View.lookup (513,4395,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,4395,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-10198862975142295),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR11LRL : native3View.lookup (513,4395,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR11LRR : native3View.lookup (513,4395,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11RL : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10878787173485114,-10198862975142295),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR11RRL : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR11RRL : native3View.lookup (513,4395,4,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,4,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-10198862975142295,-9518938776799475),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR11RRR : native3View.lookup (513,4395,5,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,5,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,4395,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR12L : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR12LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-9518938776799475,-8839014578456656),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR12LLL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-9518938776799475,-8839014578456656),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

theorem exactR12LLL : native3View.lookup (513,4395,6,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,6,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-9518938776799475,-8839014578456656),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR12LLR : native3View.lookup (513,4395,7,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,7,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-8839014578456656,-8159090380113836),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR12LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-8839014578456656,-8159090380113836),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done))) .done))

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-8839014578456656,-8159090380113836),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR12LRR : native3View.lookup (513,4395,8,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4395,8,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4843621399236970,-4305441243766195),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,4395,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR13LLL : native3View.lookup (513,4398,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4398,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,3) .done .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (513,4398,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4398,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,3) .done .done))

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR13RRL : native3View.lookup (513,4398,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4398,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (513,4398,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (513,4398,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4398,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (513,4398,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4398,4,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (513,4398,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

theorem exactR15LLR : native3View.lookup (513,4398,5,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,4398,5,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨33816109539539968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1037800557996288,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4826771131224320,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2226293268258304,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14829353475394560,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨489291965211392,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14831974100303104,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,4398,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B038
