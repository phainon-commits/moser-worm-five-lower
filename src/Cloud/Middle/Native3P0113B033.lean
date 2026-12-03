import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LLL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00LLL : native3View.lookup (113,891,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (113,891,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00RLL : native3View.lookup (113,891,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00RLR : native3View.lookup (113,891,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (113,891,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (113,891,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,5,0),boxR00RRR,exactR00RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,891,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (113,891,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (113,891,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,891,7,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,891,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (113,894,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,894,0,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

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

theorem source_R02 : hybridView.lookup (113,894,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 1, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (113,894,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,894,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,1) .done .done))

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

theorem source_R03 : hybridView.lookup (113,894,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (113,894,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,894,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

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

theorem source_R04 : hybridView.lookup (113,894,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,894,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (113,894,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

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

theorem source_R07 : hybridView.lookup (113,894,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR08LL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LRL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (113,897,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,897,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (113,897,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR09LL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (113,897,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,897,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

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

theorem source_R09 : hybridView.lookup (113,897,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,897,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (113,897,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (113,897,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨29580356482233856,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942588931329024,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14636100815030784,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24898547809334272,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (113,903,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,903,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨29580356482233856,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942588931329024,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14636100815030784,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24898547809334272,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (113,903,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,903,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨29580356482233856,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942588931329024,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14636100815030784,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24898547809334272,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (113,903,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨29580356482233856,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942588931329024,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14636100815030784,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24898547809334272,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RLL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (113,903,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,903,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (113,903,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,903,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done)))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (113,903,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,903,4,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,903,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨29580356482233856,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942588931329024,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14636100815030784,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24898547809334272,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (113,903,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,903,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨29580356482233856,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942588931329024,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14636100815030784,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24898547809334272,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (113,903,6,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,903,6,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨29580356482233856,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942588931329024,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14636100815030784,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24898547809334272,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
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

theorem source_R15 : hybridView.lookup (113,903,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B033
