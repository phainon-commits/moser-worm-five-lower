import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

theorem exactR00RRL : native3View.lookup (513,3925,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3925,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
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

theorem source_R00 : hybridView.lookup (513,3925,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨14298481221130496,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8623911976148480,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨31120897218385920,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨18014303622263040,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,3926,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,3932,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,3932,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (513,3932,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3932,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (513,3932,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3932,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR04RRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR04RRL : native3View.lookup (513,3932,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3932,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done))))

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,3932,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR05LRL : native3View.lookup (513,3932,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3932,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR05LRR : native3View.lookup (513,3932,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3932,4,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,3932,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done .done)))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,3932,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RLL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,3962,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RLL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (513,3962,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3962,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (513,3962,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (513,3962,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3962,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (513,3962,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3962,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,3962,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LLL : native3View.lookup (513,3962,3,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3962,3,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (513,3962,4,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3962,4,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (513,3962,5,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3962,5,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (513,3962,6,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3962,6,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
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

theorem source_R10 : hybridView.lookup (513,3962,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,3963,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (513,3963,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3963,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,3963,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (513,3963,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3963,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (513,3963,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3963,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR13RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (513,3963,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3963,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,3963,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

theorem exactR14LRL : native3View.lookup (513,3969,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3969,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

theorem exactR14RLL : native3View.lookup (513,3969,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3969,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def boxR14RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

theorem exactR14RRL : native3View.lookup (513,3969,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3969,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-3399620991714099),(-538180155470775,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,3969,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR15LRL : native3View.lookup (513,3970,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3970,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR15RLL : native3View.lookup (513,3970,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3970,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def boxR15RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

theorem exactR15RRL : native3View.lookup (513,3970,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,3970,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,3970,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B022
