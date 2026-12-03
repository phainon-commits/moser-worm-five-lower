import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0081B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (81,35,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,35,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (81,35,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,35,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (81,35,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-2152720621883098,0),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (81,35,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRL : native3View.lookup (81,35,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,35,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (81,35,4,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,35,4,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-2152720621883098,0),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (81,35,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (81,36,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (81,36,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,36,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨26291108188176384,[12, 0, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22701087390763776,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18184013023355136,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4881385435632640,[0, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (81,36,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (81,36,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,36,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (81,36,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,36,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (81,36,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,36,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (81,36,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (81,36,4,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,36,4,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (81,36,5,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,36,5,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (81,36,6,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,36,6,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (81,36,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (81,38,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,38,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (81,38,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (81,38,3,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,38,3,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (81,38,4,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,38,4,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (81,38,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (81,39,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,39,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (81,39,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,39,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (81,39,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (81,39,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,39,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (81,39,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,39,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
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

theorem source_R10 : hybridView.lookup (81,39,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (81,39,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (81,39,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,39,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (81,39,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,39,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (81,39,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (81,42,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,42,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (81,42,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,42,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (81,42,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,42,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)) .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (81,42,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLR : native3View.lookup (81,42,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,42,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def boxR14LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (81,42,4,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,42,4,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14RLR : native3View.lookup (81,42,5,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,42,5,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR14RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (81,42,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (81,44,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,44,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (81,44,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,44,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (81,44,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0081B001
