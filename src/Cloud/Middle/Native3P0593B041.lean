import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨8339809739917312,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14055449151464960,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6276334062439168,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9278250444800256,[7, 1, 4, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31007054453988096,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3100696185318144,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (593,1202,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1202,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (593,1202,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1202,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨8339809739917312,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14055449151464960,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6276334062439168,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9278250444800256,[7, 1, 4, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31007054453988096,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3100696185318144,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,1202,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨8339809739917312,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14055449151464960,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6276334062439168,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9278250444800256,[7, 1, 4, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31007054453988096,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3100696185318144,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR01RLL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (593,1202,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1202,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR01RLR : native3View.lookup (593,1202,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1202,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨8339809739917312,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14055449151464960,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6276334062439168,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨9278250444800256,[7, 1, 4, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31007054453988096,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3100696185318144,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,1202,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR02RLL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (593,1203,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1203,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,1203,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR03LLL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (593,1203,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1203,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR03RLL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (593,1203,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1203,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (593,1203,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1203,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (593,1203,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1203,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,1203,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RLL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (593,1205,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1205,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (593,1205,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1205,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,1205,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨35791897079086336,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4355085306112000,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10631932396372992,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8721243662993408,[12, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12557435593363200,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (593,1206,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1206,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨35791897079086336,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4355085306112000,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10631932396372992,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8721243662993408,[12, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12557435593363200,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,1206,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨35791897079086336,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4355085306112000,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10631932396372992,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8721243662993408,[12, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12557435593363200,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RLL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (593,1206,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1206,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (593,1206,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1206,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨35791897079086336,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4355085306112000,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10631932396372992,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8721243662993408,[12, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12557435593363200,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,1206,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨35791897079086336,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4355085306112000,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10631932396372992,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8721243662993408,[12, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12557435593363200,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR07RLL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (593,1206,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1206,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (593,1206,4,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1206,4,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨35791897079086336,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4355085306112000,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10631932396372992,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8721243662993408,[12, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12557435593363200,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,1206,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (593,1207,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1207,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR08RLR : native3View.lookup (593,1207,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1207,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,1207,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨11540871592958720,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8389220444712960,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31507672765923072,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20619829234333184,[10, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (593,1208,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1208,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨11540871592958720,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8389220444712960,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31507672765923072,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20619829234333184,[10, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,3) .done .done)))) .done))

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(5099431487571146,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨11540871592958720,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8389220444712960,[6, 2, 7, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31507672765923072,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20619829234333184,[10, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,1208,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR10RLL : Box := [(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (593,1216,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (593,1216,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,1216,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR11LLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (593,1216,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (593,1216,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR11LRR : native3View.lookup (593,1216,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR11RLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (593,1216,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (593,1216,6,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,6,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (593,1216,7,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1216,7,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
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

theorem source_R11 : hybridView.lookup (593,1216,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,1216,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨11667798741137408,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨36634823524424704,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22921870262377728,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨833101509988096,[6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (593,1218,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1218,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨11667798741137408,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨36634823524424704,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22921870262377728,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨833101509988096,[6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨11667798741137408,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨36634823524424704,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22921870262377728,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨833101509988096,[6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,1218,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (593,1218,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1218,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨11667798741137408,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨36634823524424704,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22921870262377728,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨833101509988096,[6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (593,1218,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1218,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨11667798741137408,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨36634823524424704,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22921870262377728,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨833101509988096,[6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 0 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨11667798741137408,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨36634823524424704,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22921870262377728,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨833101509988096,[6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,1218,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (593,1221,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1221,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (593,1221,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1221,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (593,1221,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,1221,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done))

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,1221,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B041
