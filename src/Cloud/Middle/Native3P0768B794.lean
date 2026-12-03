import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B794
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨42036978360201984,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5920581087666688,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4648880702517760,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9246389381467648,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4032243479591168,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6172521026482688,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (768,37199,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37199,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (768,37199,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37199,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨42036978360201984,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5920581087666688,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4648880702517760,[7, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9246389381467648,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4032243479591168,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6172521026482688,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,37199,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01LLL : native3View.lookup (768,37201,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37201,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨47632795263161344,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9887645883514880,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4204968332826112,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4000116041638912,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3338146465539072,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2993922051247616,[4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨47632795263161344,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9887645883514880,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4204968332826112,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4000116041638912,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3338146465539072,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2993922051247616,[4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,1) .done .done) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨47632795263161344,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9887645883514880,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4204968332826112,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4000116041638912,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3338146465539072,[3, 4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2993922051247616,[4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,37201,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨14695951278294528,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4279211551308800,[12, 0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3488232433051648,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42684037459684864,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6910161315588096,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨14695951278294528,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4279211551308800,[12, 0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3488232433051648,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42684037459684864,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6910161315588096,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (768,37202,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37202,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨14695951278294528,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4279211551308800,[12, 0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3488232433051648,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42684037459684864,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6910161315588096,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,37202,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨4904509816432128,[8, 4, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45296199048683520,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3640599931906816,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18216285240905472,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨4904509816432128,[8, 4, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45296199048683520,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3640599931906816,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18216285240905472,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨4904509816432128,[8, 4, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45296199048683520,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3640599931906816,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18216285240905472,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨4904509816432128,[8, 4, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45296199048683520,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3640599931906816,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18216285240905472,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,37207,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨4904509816432128,[8, 4, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45296199048683520,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3640599931906816,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18216285240905472,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨4904509816432128,[8, 4, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨45296199048683520,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3640599931906816,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18216285240905472,[3, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,37207,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨27400465508615936,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5279084469619712,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30588680612525824,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8266298586975744,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨523064860190720,[2, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done .done)))

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (768,37210,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37210,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (768,37210,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37210,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨27400465508615936,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5279084469619712,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30588680612525824,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8266298586975744,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨523064860190720,[2, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,37210,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (768,37210,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37210,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (768,37210,3,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37210,3,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (768,37210,4,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37210,4,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (768,37210,5,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37210,5,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨27400465508615936,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5279084469619712,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30588680612525824,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8266298586975744,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨523064860190720,[2, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,37210,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR07LLL : native3View.lookup (768,37214,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37214,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨33937223822813184,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15948099707696128,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12754125412406784,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5857118776957952,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3561026318053888,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (768,37214,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37214,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨33937223822813184,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15948099707696128,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12754125412406784,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5857118776957952,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3561026318053888,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨33937223822813184,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15948099707696128,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12754125412406784,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5857118776957952,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3561026318053888,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,37214,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR08LLL : native3View.lookup (768,37214,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37214,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨33937223822813184,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15948099707696128,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12754125412406784,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5857118776957952,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3561026318053888,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done)

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (768,37214,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37214,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨33937223822813184,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15948099707696128,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12754125412406784,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5857118776957952,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3561026318053888,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨33937223822813184,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15948099707696128,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12754125412406784,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5857118776957952,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3561026318053888,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,37214,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨41756355542665728,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9040479318340352,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21260759176921856,[3, 5, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨41756355542665728,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9040479318340352,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21260759176921856,[3, 5, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,37216,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨41756355542665728,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9040479318340352,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21260759176921856,[3, 5, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (768,37216,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37216,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨41756355542665728,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9040479318340352,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21260759176921856,[3, 5, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨41756355542665728,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9040479318340352,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21260759176921856,[3, 5, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (768,37216,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37216,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨41756355542665728,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9040479318340352,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21260759176921856,[3, 5, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,37216,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨24336171363001600,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47721422674926336,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR11LLR : native3View.lookup (768,37217,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨24336171363001600,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47721422674926336,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (768,37217,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,1,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨24336171363001600,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47721422674926336,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (768,37217,2,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,2,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨24336171363001600,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47721422674926336,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (768,37217,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,37217,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (768,37217,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done)) .done))

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (768,37217,5,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,5,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (768,37217,6,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,6,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (768,37217,7,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37217,7,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,37217,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (768,37220,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37220,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (768,37220,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37220,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨6917110736275456,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨65140483301652480,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,37220,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨6917110736275456,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨65140483301652480,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,37220,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (768,37220,2,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37220,2,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (768,37220,3,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37220,3,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRL : native3View.lookup (768,37220,4,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37220,4,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (768,37220,5,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,37220,5,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨6917110736275456,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨65140483301652480,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,37220,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B794
