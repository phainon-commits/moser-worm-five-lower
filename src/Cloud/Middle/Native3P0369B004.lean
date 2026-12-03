import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,225,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (369,227,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,227,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR01RRL : native3View.lookup (369,227,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,227,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,227,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (0,3) .done (.branch (2,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (369,227,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,227,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LRR : native3View.lookup (369,227,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,227,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,227,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (369,229,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,229,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,229,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (369,231,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (369,231,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (369,231,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,231,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05LLL : native3View.lookup (369,231,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05LRL : native3View.lookup (369,231,4,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,4,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (369,231,5,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,5,0),boxR05LRR,exactR05LRR,hit⟩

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

def boxR05R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05RLL : native3View.lookup (369,231,6,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,6,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (369,231,7,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,7,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (369,231,8,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,8,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (369,231,9,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,9,0),boxR05RRR,exactR05RRR,hit⟩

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

theorem source_R05 : hybridView.lookup (369,231,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (369,231,10,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,10,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (369,231,11,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,11,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,231,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (369,231,12,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,231,12,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,231,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (369,233,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,233,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR08RLR : native3View.lookup (369,233,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,233,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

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

theorem source_R08 : hybridView.lookup (369,233,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (369,233,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,233,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (369,233,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,233,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (369,233,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,233,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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

theorem source_R09 : hybridView.lookup (369,233,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,233,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,233,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (369,234,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,234,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (369,234,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,234,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (369,234,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,234,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (369,234,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,234,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,234,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (369,234,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,234,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 3, 6, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (369,234,5,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,234,5,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (369,234,6,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,234,6,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (369,234,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (369,235,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (369,235,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (369,235,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14RRL : native3View.lookup (369,235,3,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,3,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (369,235,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,4,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,235,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (369,235,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RLR : native3View.lookup (369,235,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15RRL : native3View.lookup (369,235,7,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,235,7,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,1359848396685639),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (369,235,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B004
