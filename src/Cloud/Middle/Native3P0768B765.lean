import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B765
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (768,36367,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36367,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (768,36367,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36367,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (768,36367,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36367,5,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,36367,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (768,36367,7,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36367,7,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (768,36367,8,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36367,8,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (768,36367,9,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36367,9,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,36367,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨51547327212252672,[8, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20510266825675264,[1, 8, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02LRL : native3View.lookup (768,36371,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36371,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (768,36371,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36371,1,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨51547327212252672,[8, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20510266825675264,[1, 8, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (768,36371,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36371,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (768,36371,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36371,3,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,36371,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,36373,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR04LLL : native3View.lookup (768,36378,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36378,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04LLR : native3View.lookup (768,36378,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36378,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (768,36378,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36378,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (768,36378,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36378,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨17506231823069184,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨17698503515273728,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨20792884562955776,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16059974136629248,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,36378,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR05LLL : native3View.lookup (768,36378,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36378,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨17506231823069184,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨17698503515273728,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨20792884562955776,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16059974136629248,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨17506231823069184,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨17698503515273728,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨20792884562955776,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16059974136629248,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,36378,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (768,36378,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36378,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (768,36378,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36378,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨17506231823069184,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨17698503515273728,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨20792884562955776,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16059974136629248,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,36378,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨15310088411855616,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10997406799888640,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7368238674896128,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5702316564302848,[11, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12768841986527744,[6, 2, 7, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4819417372449024,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15091284228007936,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,36380,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,36380,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (768,36380,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (768,36380,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,2,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (768,36380,3,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,3,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (768,36380,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,36380,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,5,0),boxR08RRR,exactR08RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,36380,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (768,36380,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (768,36380,7,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,7,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (768,36380,8,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,8,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 8, 5, 4, 12]⟩,(.cut 4 10 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done))) .done) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (768,36380,9,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,9,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,36380,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨15310088411855616,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10997406799888640,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7368238674896128,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5702316564302848,[11, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12768841986527744,[6, 2, 7, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4819417372449024,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15091284228007936,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) (.branch (1,1) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,36380,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (768,36380,10,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,10,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (768,36380,11,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,11,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (768,36380,12,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,12,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,3) .done .done)) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (768,36380,13,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,13,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (768,36380,14,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,14,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done))

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,36380,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (768,36380,15,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,15,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (768,36380,16,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,16,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (768,36380,17,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,17,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (768,36380,18,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,18,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (768,36380,19,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,19,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (768,36380,20,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,20,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (768,36380,21,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,21,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (768,36380,22,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36380,22,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,36380,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13LLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (768,36383,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (768,36383,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (768,36383,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (768,36383,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13RLR : native3View.lookup (768,36383,4,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,4,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (768,36383,5,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,5,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (768,36383,6,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,6,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,36383,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,36383,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (768,36383,8,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,8,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR15LRR : native3View.lookup (768,36383,9,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36383,9,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,36383,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B765
