import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR00LRL : native3View.lookup (113,781,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,781,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR00RRL : native3View.lookup (113,781,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,781,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨24502639040373760,[5, 1, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1649033411799296,[0, 5, 10, 11, 7]⟩,.terminal⟩,⟨⟨10880897731676672,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4927078985096960,[1, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4751991556190976,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7455668742172928,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨17890284570617344,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (113,781,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (113,781,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,781,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (113,781,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,781,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,781,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨24502639040373760,[5, 1, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1649033411799296,[0, 5, 10, 11, 7]⟩,.terminal⟩,⟨⟨10880897731676672,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4927078985096960,[1, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4751991556190976,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7455668742172928,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨17890284570617344,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)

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

theorem source_R02 : hybridView.lookup (113,781,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR03LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done))) .done)) .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,781,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨37784800355435520,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨10633479946582784,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨23639313735909632,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,783,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨37784800355435520,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨10633479946582784,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨23639313735909632,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,783,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨37784800355435520,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨10633479946582784,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨23639313735909632,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,783,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (113,789,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,789,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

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

def boxR07R : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,789,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08LLL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (113,789,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,789,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 11, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,789,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR09LLL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (113,789,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,789,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-12916323731298583,-11839963420357035),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,789,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR10LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR10LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR10LLL : native3View.lookup (113,810,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR10LLR : native3View.lookup (113,810,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR10RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 4]⟩,(.cut 0 2 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,810,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR11LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR11LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR11LLL : native3View.lookup (113,810,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LLR : native3View.lookup (113,810,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR11RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR11RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 4]⟩,(.cut 0 2 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,810,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR12LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR12LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR12LLL : native3View.lookup (113,810,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR12LLR : native3View.lookup (113,810,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR12RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,810,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR13LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR13LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR13LLL : native3View.lookup (113,810,6,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,6,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR13LLR : native3View.lookup (113,810,7,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,7,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR13RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR13RLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

theorem exactR13RLL : native3View.lookup (113,810,8,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,810,8,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,810,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR14LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR14RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,810,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR15LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR15LLL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 11, 7]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR15RL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 11, 7]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,810,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B027
