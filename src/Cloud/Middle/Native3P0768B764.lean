import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B764
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR00LLL : native3View.lookup (768,36357,7,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,7,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (768,36357,8,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,8,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (768,36357,9,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,9,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (768,36357,10,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,10,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (768,36357,11,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,11,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (768,36357,12,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,12,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (768,36357,13,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,13,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (768,36357,14,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,14,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,36357,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (768,36357,15,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,15,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,36357,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR02LLL : native3View.lookup (768,36357,16,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,16,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR02LLR : native3View.lookup (768,36357,17,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,17,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))) .done)) .done) .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (768,36357,18,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,18,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,36357,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR03LLL : native3View.lookup (768,36357,19,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,19,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (768,36357,20,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,20,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (768,36357,21,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,21,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (768,36357,22,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36357,22,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,36357,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (768,36359,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,36359,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR05LRL : native3View.lookup (768,36359,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (768,36359,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (768,36359,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (768,36359,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,36359,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (768,36359,5,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,5,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,36359,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done .done) .done)))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR07LRR : native3View.lookup (768,36359,6,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,6,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,36359,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (768,36359,7,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,7,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (768,36359,8,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,8,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,36359,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨5341575047032320,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25997269596871680,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20548178478961664,[2, 1, 8, 5, 4, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9258982756615424,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10911588158446848,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (1,3) .done .done)) .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR09LRL : native3View.lookup (768,36359,9,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,9,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (768,36359,10,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36359,10,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,36359,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (768,36361,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LRR : native3View.lookup (768,36361,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (768,36361,2,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,2,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (768,36361,3,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,3,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (768,36361,4,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,4,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,36361,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (768,36361,9,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,9,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (768,36361,10,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,10,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (768,36361,11,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,11,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (768,36361,12,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,12,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (768,36361,13,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,13,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (768,36361,14,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,14,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,36361,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (768,36361,15,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,15,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (768,36361,16,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,16,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,3) .done .done))

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR12RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (768,36361,17,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,17,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (768,36361,18,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,18,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,36361,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (768,36361,19,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,19,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (768,36361,20,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,20,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (768,36361,21,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,21,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (768,36361,22,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,22,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,36361,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (768,36361,25,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,25,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (768,36361,26,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,26,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (768,36361,27,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,27,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,36361,28,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,28,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (768,36361,29,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,29,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,36361,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (768,36361,30,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,30,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR15LRL : native3View.lookup (768,36361,31,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,31,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (768,36361,32,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,32,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,36361,33,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,33,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (768,36361,34,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36361,34,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,36361,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B764
