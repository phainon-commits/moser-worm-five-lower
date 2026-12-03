import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B742
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR00LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (768,36038,9,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,9,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (768,36038,10,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,10,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (768,36038,11,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,11,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (768,36038,12,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,12,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,36038,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,36038,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (768,36038,13,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,13,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (768,36038,14,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,14,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,36038,15,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,15,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,36038,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (768,36038,16,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,16,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (768,36038,17,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,17,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03LRL : native3View.lookup (768,36038,18,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,18,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (768,36038,19,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,19,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (768,36038,20,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,20,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (768,36038,21,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,21,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done) .done))

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (768,36038,22,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,22,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,36038,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (768,36038,23,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,23,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (768,36038,24,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,24,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (768,36038,25,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,25,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (768,36038,26,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,26,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (768,36038,27,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,27,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (768,36038,28,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,28,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (768,36038,29,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,29,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (768,36038,30,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36038,30,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,36038,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨49213541814399744,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨16563805003148032,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6280247220380160,[6, 2, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨49213541814399744,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨16563805003148032,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6280247220380160,[6, 2, 1, 4, 12, 0]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done)))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,36039,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR06RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (768,36040,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,36040,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (768,36040,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,36040,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (768,36040,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (768,36040,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR08LRR : native3View.lookup (768,36040,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,36040,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (768,36040,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR09LRR : native3View.lookup (768,36040,6,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,6,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,1768559438007110),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR09RRL : native3View.lookup (768,36040,7,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,7,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR09RRR : native3View.lookup (768,36040,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,8,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,36040,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (768,36040,9,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,9,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (768,36040,10,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,10,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (768,36040,11,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,11,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LRR : native3View.lookup (768,36040,12,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,12,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RLL : native3View.lookup (768,36040,13,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,13,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10RRL : native3View.lookup (768,36040,14,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,14,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,36040,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (768,36040,15,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,15,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11LRL : native3View.lookup (768,36040,16,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,16,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11LRR : native3View.lookup (768,36040,17,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,17,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR11RRL : native3View.lookup (768,36040,18,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36040,18,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,36040,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (768,36042,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (768,36042,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,36042,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,1768559438007110),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (768,36042,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,1768559438007110),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LRR : native3View.lookup (768,36042,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,1768559438007110),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RLL : native3View.lookup (768,36042,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done))) .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RRL : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,1768559438007110),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RRL : native3View.lookup (768,36042,5,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,5,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (768,36042,6,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,6,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,36042,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14RLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,1768559438007110),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (768,36042,7,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,7,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14RRL : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,1768559438007110),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,36042,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (768,36042,8,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,8,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (768,36042,9,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,9,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (768,36042,10,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,10,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (768,36042,11,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,11,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (768,36042,12,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,12,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RRL : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RRL : native3View.lookup (768,36042,13,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36042,13,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-6459279884256787),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,36042,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B742
