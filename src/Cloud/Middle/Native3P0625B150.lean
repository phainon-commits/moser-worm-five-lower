import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B150
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,0)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (625,6494,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(6119317785085375,6799241983428195),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (625,6494,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,6494,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,0)]

def boxR01L : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(6119317785085375,6799241983428195),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (625,6494,2,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,2,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(6119317785085375,6799241983428195),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (625,6494,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,6494,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,0)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (625,6494,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(7479166181771014,8159090380113834),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (625,6494,5,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,5,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(6799241983428195,7479166181771014),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (625,6494,6,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,6,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(7479166181771014,8159090380113834),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LRR : native3View.lookup (625,6494,7,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,7,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,6494,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,0)]

def boxR03L : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(6799241983428195,7479166181771014),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (625,6494,8,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,8,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,5305678314021330),(7479166181771014,8159090380113834),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LLR : native3View.lookup (625,6494,9,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,9,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(6799241983428195,7479166181771014),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LRL : native3View.lookup (625,6494,10,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,10,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(5305678314021330,7074237752028440),(7479166181771014,8159090380113834),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LRR : native3View.lookup (625,6494,11,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6494,11,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(62489100142917890,63668139768255964),(335584153361849134,336026293221350912),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5650891632443131,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,6494,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (625,6499,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6499,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (625,6499,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6499,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (625,6499,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6499,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (625,6499,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (625,6500,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6500,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (625,6500,2,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6500,2,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (625,6500,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6500,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (625,6500,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (625,6502,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6502,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06LRL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06LRL : native3View.lookup (625,6502,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6502,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (625,6502,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6502,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (625,6502,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6502,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,6502,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨28197244029654016,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨41716687629463296,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨2143662378810624,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR07RLL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (625,6503,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6503,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07RRL : native3View.lookup (625,6503,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6503,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,6503,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR08LL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (625,6505,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6505,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (625,6505,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6505,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (625,6505,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6505,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (625,6505,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(0,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (625,6507,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6507,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (625,6507,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6507,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,6507,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(0,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RLL : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (625,6507,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6507,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (625,6507,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6507,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,6507,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (625,6510,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6510,0,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (625,6510,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6510,1,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (625,6510,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (625,6510,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6510,2,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨35481675879362560,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24302428272727296,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5132642840817664,[3, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4281139438361600,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨2859707606658816,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done .done) .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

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

theorem source_R12 : hybridView.lookup (625,6510,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨19029890560259328,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18210457794401536,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12738155297869824,[12, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3585803619271936,[1, 3, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7132481174940416,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11360805591184896,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨19029890560259328,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18210457794401536,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12738155297869824,[12, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3585803619271936,[1, 3, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7132481174940416,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11360805591184896,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR13RLR : native3View.lookup (625,6516,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6516,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨19029890560259328,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18210457794401536,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨12738155297869824,[12, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3585803619271936,[1, 3, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7132481174940416,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11360805591184896,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (625,6516,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LRR : native3View.lookup (625,6517,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6517,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,6517,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (1,0) (.branch (1,1) (.branch (2,0) .done .done) .done) .done))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨25866032472514304,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨950109169763072,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨17895389658403584,[10, 1, 11, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1548703463705088,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12748773435613952,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13048585837927936,[12, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RRR : native3View.lookup (625,6518,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6518,0,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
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

theorem source_R15 : hybridView.lookup (625,6518,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B150
