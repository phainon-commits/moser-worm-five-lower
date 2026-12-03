import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (369,245,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,245,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (369,245,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,245,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (369,245,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,245,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,245,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,245,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RLL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR02RLL : native3View.lookup (369,248,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,248,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (369,248,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,248,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (369,248,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,248,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-3767261088295421),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (369,248,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,248,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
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

theorem source_R02 : hybridView.lookup (369,248,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨39269543645226496,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨26408160099215104,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨6379890293486336,[0, 2, 1, 3, 6]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,256,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨39269543645226496,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨26408160099215104,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨6379890293486336,[0, 2, 1, 3, 6]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (369,256,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,256,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,256,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨39269543645226496,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨26408160099215104,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨6379890293486336,[0, 2, 1, 3, 6]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (369,256,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,256,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,256,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (369,280,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,280,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (369,280,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,280,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 11, 1, 3, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (369,280,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,280,2,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨10760594748849152,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨36309452759525632,[1, 3, 6, 0, 7, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24987546529553152,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,280,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (369,280,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,280,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07LLR : native3View.lookup (369,280,4,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,280,4,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (369,280,5,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,280,5,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07LRR : native3View.lookup (369,280,6,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,280,6,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨10760594748849152,[0, 2, 1, 3, 6]⟩,.terminal⟩,⟨⟨36309452759525632,[1, 3, 6, 0, 7, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24987546529553152,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,280,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08LL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08LLL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR08LLR : native3View.lookup (369,318,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08LRL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR08LRR : native3View.lookup (369,318,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08RL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08RLL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR08RLR : native3View.lookup (369,318,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (369,318,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,318,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09LL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09LLL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR09LLL : native3View.lookup (369,318,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09LRL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (369,318,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09RL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09RLL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR09RLL : native3View.lookup (369,318,6,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,6,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09RRL : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR09RRL : native3View.lookup (369,318,7,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,318,7,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,318,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,318,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,0),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 1, 5, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 1, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 1, 3, 5, 6]⟩,(.cut 3 8 true (.side 11 true) (.cut 0 2 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-4305441243766195,0),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨31045887138712832,[10, 11, 1, 5, 6, 0, 7, 8]⟩,.terminal⟩,⟨⟨41011706899215104,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,327,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR12LLL : native3View.lookup (369,383,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,383,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR12LLR : native3View.lookup (369,383,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,383,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨15140857667336192,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨5622600592067328,[0, 8, 1, 6]⟩,.terminal⟩,⟨⟨36153278111188224,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨15140857667336192,[0, 8, 3, 1, 6]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR12RLL : native3View.lookup (369,383,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,383,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR12RLR : native3View.lookup (369,383,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,383,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨15140857667336192,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨5622600592067328,[0, 8, 1, 6]⟩,.terminal⟩,⟨⟨36153278111188224,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨15140857667336192,[0, 8, 3, 1, 6]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,383,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨61480171742674688,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨10577422295253248,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR13RL : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR13RLL : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done))) .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR13RRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,422,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LL : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨61480171742674688,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨10577422295253248,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LRL : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,422,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨47334172207806976,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨24723421830120960,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨47334172207806976,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨24723421830120960,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (369,427,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,427,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨47334172207806976,[6, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨24723421830120960,[1, 6, 12, 0, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (369,427,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,427,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,427,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B006
