import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B176
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR00LLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (625,7025,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7025,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR00RLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (625,7025,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7025,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,7025,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,7026,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR02LLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (625,7026,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7026,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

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

theorem source_R02 : hybridView.lookup (625,7026,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03LLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,7027,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,7030,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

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

def boxR05R : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RLL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (625,7030,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7030,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (625,7030,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7030,1,0),boxR05RRR,exactR05RRR,hit⟩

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

theorem source_R05 : hybridView.lookup (625,7030,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,7032,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (625,7032,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7032,1,0),boxR07RRR,exactR07RRR,hit⟩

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

theorem source_R07 : hybridView.lookup (625,7032,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,7032,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (625,7032,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7032,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (625,7032,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7032,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,7032,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,7033,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done))) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (625,7033,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7033,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(7479166181771014,8159090380113834),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (625,7033,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7033,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,7033,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done)))) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)) .done) .done))

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,7036,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (625,7036,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7036,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,7036,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (625,7036,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7036,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,7036,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (625,7036,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,7036,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨18746057024275456,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25981559980346880,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5678294323919360,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21651682709386240,[2, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,7036,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B176
