import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (334,377,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,377,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (334,377,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (334,377,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,377,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,136179076726547474),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (334,377,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done)))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,379,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,3537118876014220),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (334,379,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,379,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (334,379,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (334,379,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,379,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,379,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (334,379,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,379,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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

theorem source_R05 : hybridView.lookup (334,379,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (334,384,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,384,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨37497758188859136,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6738315870514432,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨23784326496403968,[4, 0, 8, 2, 3, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4037193482150400,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 4, 12, 9]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (334,384,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,384,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨37497758188859136,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6738315870514432,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨23784326496403968,[4, 0, 8, 2, 3, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4037193482150400,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,384,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (334,384,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,384,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨37497758188859136,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6738315870514432,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨23784326496403968,[4, 0, 8, 2, 3, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4037193482150400,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,384,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,385,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RLR : native3View.lookup (334,385,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,385,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,385,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (334,385,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,385,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (334,385,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (334,385,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,385,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (334,385,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,385,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (334,385,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (334,386,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RRR : native3View.lookup (334,388,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,388,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,388,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨39919533028781312,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4283640593808128,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25320425886756352,[4, 0, 8, 2, 3, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2533994528582144,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨39919533028781312,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4283640593808128,[7, 0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25320425886756352,[4, 0, 8, 2, 3, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2533994528582144,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,388,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(14148475504056880,16506554754733027),(134410517288540364,137947636164554584),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (334,390,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,390,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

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

theorem source_R15 : hybridView.lookup (334,390,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B009
