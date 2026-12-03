import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B150
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (848,4065,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4065,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,1) (.branch (0,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done) .done) .done)))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (848,4065,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4065,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,4065,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01RLL : native3View.lookup (848,4066,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4066,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (848,4066,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4066,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (848,4066,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4066,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (848,4066,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4066,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,4066,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR02RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR02RLL : native3View.lookup (848,4066,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4066,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (848,4066,5,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4066,5,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,4066,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR03RLR : native3View.lookup (848,4066,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4066,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,4066,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR04RLL : native3View.lookup (848,4067,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4067,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR04RLR : native3View.lookup (848,4067,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4067,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR04RRL : native3View.lookup (848,4067,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4067,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR04RRR : native3View.lookup (848,4067,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4067,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,4067,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 1, 3, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) (.branch (0,1) .done .done) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,4067,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06RLL : native3View.lookup (848,4068,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4068,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR06RLR : native3View.lookup (848,4068,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4068,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06RRL : native3View.lookup (848,4068,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4068,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (848,4068,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4068,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,4068,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (848,4077,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07LLR : native3View.lookup (848,4077,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07LRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (848,4077,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07LRR : native3View.lookup (848,4077,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR07RLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (848,4077,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (848,4077,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07RRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (848,4077,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (848,4077,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4077,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,4077,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (848,4078,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4078,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LLR : native3View.lookup (848,4078,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4078,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (848,4078,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4078,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (848,4078,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4078,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (848,4078,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4078,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (848,4078,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4078,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,4078,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (848,4079,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4079,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (848,4079,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4079,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (848,4079,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4079,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (848,4079,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4079,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (848,4079,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4079,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,4079,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,28296951008113761),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (848,4079,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4079,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (848,4079,6,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4079,6,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,21222713256085320),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(21222713256085320,28296951008113761),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,4079,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (848,4098,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4098,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,4098,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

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

def boxR12R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,4098,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR13LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (848,4099,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4099,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (848,4099,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4099,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (848,4099,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4099,2,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,4099,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (848,4099,3,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4099,3,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

def boxR14R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,4099,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR15LL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR15LLL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (848,4108,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4108,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (848,4108,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4108,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15LRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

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

def boxR15R : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR15RLL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (848,4108,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,4108,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,4108,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B150
