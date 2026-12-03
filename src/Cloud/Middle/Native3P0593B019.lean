import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,1768559438007110),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(1768559438007110,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (593,734,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,734,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,734,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR01LRL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (593,734,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,734,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR01RRL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (593,734,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,734,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (593,734,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,734,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (593,734,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR02LL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (593,734,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,734,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (593,734,5,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,734,5,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-339962099171410,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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

theorem source_R02 : hybridView.lookup (593,734,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (593,736,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,736,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (593,736,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,736,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,736,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (593,736,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,736,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RLL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR04RLL : native3View.lookup (593,736,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,736,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done .done) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (593,736,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,736,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (593,736,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,736,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,736,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,14148475504056880),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LLL : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05LLR : native3View.lookup (593,736,6,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,736,6,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(67205258644270184,68384298269608258),(338679132378361577,339563412097365133),(10611356628042660,14148475504056880),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,736,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (593,737,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,737,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨32873672975095808,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24863652599182848,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8491528612424448,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5828739851224832,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨32873672975095808,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24863652599182848,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8491528612424448,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5828739851224832,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,737,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07LLL : native3View.lookup (593,737,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,737,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨32873672975095808,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24863652599182848,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8491528612424448,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5828739851224832,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨32873672975095808,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24863652599182848,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8491528612424448,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5828739851224832,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,737,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (593,738,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,738,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (593,738,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,738,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,738,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,738,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)) .done))

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (593,739,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,739,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (593,739,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,739,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,739,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,739,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (593,739,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,739,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (593,739,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,739,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(10611356628042660,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,739,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (593,739,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,739,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR13RLR : native3View.lookup (593,739,5,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,739,5,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(10611356628042660,14148475504056880),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,739,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(325414936593308252,328952055469322472),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨65402481614068224,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1637165674207744,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨1468090863888384,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨3549855885763584,[6, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (593,742,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,742,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,742,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(325414936593308252,328952055469322472),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨65402481614068224,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1637165674207744,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨1468090863888384,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨3549855885763584,[6, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (593,742,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,742,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (593,742,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,742,2,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,742,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B019
