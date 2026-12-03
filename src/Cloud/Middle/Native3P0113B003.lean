import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨31556101396215296,[8, 5, 1, 3, 7, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31189026454921984,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9312466186790656,[1, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00LRL : native3View.lookup (113,89,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,89,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (113,89,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,89,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨31556101396215296,[8, 5, 1, 3, 7, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31189026454921984,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9312466186790656,[1, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (113,89,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,89,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (113,89,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,89,5,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,89,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨31556101396215296,[8, 5, 1, 3, 7, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31189026454921984,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9312466186790656,[1, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR01LRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (113,89,6,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,89,6,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨31556101396215296,[8, 5, 1, 3, 7, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31189026454921984,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9312466186790656,[1, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR01RRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (113,89,7,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,89,7,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,89,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (113,91,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,91,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (113,91,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,91,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done))) .done)) .done)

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

theorem source_R02 : hybridView.lookup (113,91,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,91,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (113,91,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(0,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,93,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(0,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 2 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 2 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(68384298269608258,69563337894946331),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,94,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (113,95,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,95,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,95,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(0,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(0,3537118876014220),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,99,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(69563337894946331,70742377520284405),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,102,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR10LL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (113,117,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,117,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done))) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (113,117,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,117,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (113,117,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (113,117,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,117,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,1) .done .done)) .done))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (113,117,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR12LL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 3, 11, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (113,117,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,117,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (113,117,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR13LL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (113,117,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,117,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(69563337894946331,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (113,117,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14LLR : native3View.lookup (113,124,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14LRL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (113,124,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (113,124,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR14RLL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (113,124,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (113,124,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RRL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (113,124,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (113,124,6,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,6,0),boxR14RRR,exactR14RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,124,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR15LRL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (113,124,7,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,124,7,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done) .done)) .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,124,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B003
