import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B159
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,8629,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨45460172198643456,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16359416414672640,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨10238005424611840,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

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

def boxR01R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨45460172198643456,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16359416414672640,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨10238005424611840,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3229080932824647),(-8839014578456656,-8159090380113836),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (513,8629,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8629,0,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,8629,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (513,8632,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8632,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (513,8632,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8632,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,8632,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,8632,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (2,1) (.branch (0,0) .done .done) .done) .done) .done) .done))))

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,8632,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,8632,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06L : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06RL : Box := [(62489100142917890,63078619955586927),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06RRL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (513,8633,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8633,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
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

theorem source_R06 : hybridView.lookup (513,8633,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07L : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,8633,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08L : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(62489100142917890,63078619955586927),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08RL : Box := [(62489100142917890,63078619955586927),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08RRL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR08RRL : native3View.lookup (513,8633,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8633,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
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

theorem source_R08 : hybridView.lookup (513,8633,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR09L : Box := [(62489100142917890,63078619955586927),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨48542584346183680,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23515009691744256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR09RL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR09RLL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (513,8634,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8634,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR09RRL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR09RRR : native3View.lookup (513,8634,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8634,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,8634,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10L : Box := [(62489100142917890,63078619955586927),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨48542584346183680,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23515009691744256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RLL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RLL : native3View.lookup (513,8634,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8634,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (513,8634,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8634,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RRL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (513,8634,4,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8634,4,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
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

theorem source_R10 : hybridView.lookup (513,8634,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11L : Box := [(62489100142917890,63078619955586927),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨48542584346183680,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23515009691744256,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RLL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR11RLL : native3View.lookup (513,8634,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8634,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RRL : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR11RRL : native3View.lookup (513,8634,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8634,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(62489100142917890,63078619955586927),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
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

theorem source_R11 : hybridView.lookup (513,8634,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(62489100142917890,63078619955586927),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12L : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LLL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LLR : native3View.lookup (513,8635,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8635,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LRL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-7479166181771017),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-7479166181771017,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LRR : native3View.lookup (513,8635,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8635,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(62489100142917890,63078619955586927),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12RL : Box := [(62489100142917890,63078619955586927),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(62489100142917890,63078619955586927),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,8635,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63078619955586927),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13L : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13LL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13LLL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LLL : native3View.lookup (513,8635,3,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8635,3,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (513,8635,4,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8635,4,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13LRL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (513,8635,5,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8635,5,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (513,8635,6,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8635,6,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(62489100142917890,63078619955586927),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,8635,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63078619955586927),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-6119317785085377),(-5112711476972357,-4843621399236970),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6119317785085377,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(62489100142917890,63078619955586927),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-6799241983428197,-5439393586742557),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,8635,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15L : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(63078619955586927,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨18804931813442816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨53252662224485120,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (513,8636,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RL : Box := [(63078619955586927,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨18804931813442816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨53252662224485120,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RRL : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RRL : native3View.lookup (513,8636,3,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,3,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(63078619955586927,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3498171010560034),(-8159090380113836,-6799241983428197),(-5112711476972357,-4843621399236970),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RRR : native3View.lookup (513,8636,4,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8636,4,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,8636,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B159
