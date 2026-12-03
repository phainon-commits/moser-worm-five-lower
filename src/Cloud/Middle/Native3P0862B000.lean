import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0862B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR00LL : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR00LLL : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR00RL : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR00RLL : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (862,138,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01LL : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01LLL : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (862,139,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02LL : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,11790396253380733),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,11790396253380733),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (862,140,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done .done))

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (862,153,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR03LRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (862,153,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (862,153,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03RLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (862,153,3,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,3,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (862,153,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03RRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (862,153,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RRR : native3View.lookup (862,153,6,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,6,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (862,153,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (862,153,7,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,7,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (862,153,8,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,8,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (862,153,9,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,9,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (862,153,10,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,10,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (862,153,11,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,11,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04RRL : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (862,153,12,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,12,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04RRR : native3View.lookup (862,153,13,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,153,13,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (862,153,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (862,205,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR05LRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (862,205,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (862,205,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (862,205,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (862,205,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR05RRL : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (862,205,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (862,205,6,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,6,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (862,205,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (862,205,7,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,7,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (862,205,8,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,8,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR06RRL : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (862,205,9,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,9,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR06RRR : native3View.lookup (862,205,10,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,205,10,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (862,205,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR07RL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR07RRL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (862,222,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08LL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08LLL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08LRL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (862,222,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (862,298,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 3, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (862,298,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (862,298,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (862,298,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11LRL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (862,298,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR11LRR : native3View.lookup (862,298,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11RRL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR11RRR : native3View.lookup (862,298,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (862,298,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 3, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done .done) .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (862,298,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (862,298,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR14LRL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (862,298,5,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,5,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (862,298,6,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,6,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (862,298,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (862,298,7,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(862,298,7,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (862,298,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0862B000
