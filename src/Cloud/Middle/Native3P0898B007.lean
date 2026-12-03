import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0898B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,1076360310941548)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨16278786627226880,[0, 2, 1, 10, 11]⟩,.terminal⟩,⟨⟨44420686353140480,[11, 0, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11358121057560576,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (898,1332,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,1076360310941548)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨16278786627226880,[0, 2, 1, 10, 11]⟩,.terminal⟩,⟨⟨44420686353140480,[11, 0, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11358121057560576,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (898,1332,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 5, 10]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (898,1333,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def boxR03LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

theorem exactR03LLL : native3View.lookup (898,1333,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1333,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

theorem exactR03LLR : native3View.lookup (898,1333,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1333,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (898,1333,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR04LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR04LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

theorem exactR04LLL : native3View.lookup (898,1333,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1333,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

theorem exactR04LLR : native3View.lookup (898,1333,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1333,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (898,1333,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR05LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

theorem exactR05LLL : native3View.lookup (898,1333,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1333,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def boxR05LRL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,221069929750888758),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (898,1333,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (898,1353,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR07LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

theorem exactR07LLL : native3View.lookup (898,1353,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1353,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,221069929750888758),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (898,1353,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (898,1353,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR09RRL : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (898,1585,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1585,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR09RRR : native3View.lookup (898,1585,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1585,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (898,1585,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR10RRL : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (898,1585,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1585,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (898,1585,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11LLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (898,1591,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (898,1591,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11LRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR11LRR : native3View.lookup (898,1591,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR11RLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (898,1591,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12LLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (898,1591,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (898,1591,4,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,4,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR12LRL : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (898,1591,5,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,5,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (898,1591,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (898,1591,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14RLL : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (898,1591,6,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,6,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (898,1591,7,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,7,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (898,1591,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15LLL : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (898,1591,8,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,8,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (898,1591,9,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,9,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15LRL : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (898,1591,10,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(898,1591,10,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 8, 4, 5]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (898,1591,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0898B007
