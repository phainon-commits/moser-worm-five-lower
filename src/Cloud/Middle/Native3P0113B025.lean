import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR00LLL : native3View.lookup (113,723,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,723,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,723,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,723,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨59661527850905600,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨9064766980819200,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨3331299206203136,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (113,728,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,728,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (113,728,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (113,728,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨29948241563574528,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨6909785232188160,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨92995537858816,[0, 9, 5, 3, 7]⟩,.terminal⟩,⟨⟨17684254231542784,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17422317472763648,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (1,0) (.branch (0,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨29948241563574528,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨6909785232188160,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨92995537858816,[0, 9, 5, 3, 7]⟩,.terminal⟩,⟨⟨17684254231542784,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17422317472763648,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨29948241563574528,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨6909785232188160,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨92995537858816,[0, 9, 5, 3, 7]⟩,.terminal⟩,⟨⟨17684254231542784,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17422317472763648,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (113,742,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨29948241563574528,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨6909785232188160,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨92995537858816,[0, 9, 5, 3, 7]⟩,.terminal⟩,⟨⟨17684254231542784,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17422317472763648,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11839963420357035),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,742,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,11558711371827932),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,11558711371827932),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,11558711371827932),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,11558711371827932),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,11558711371827932),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 11, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,748,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,11898673470999342),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,11898673470999342),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,11898673470999342),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,11898673470999342),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,11898673470999342),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,749,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11898673470999342,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11898673470999342,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11898673470999342,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11898673470999342,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11898673470999342,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,750,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 11, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,751,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,7074237752028440),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,752,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,74279496396298625),(84006573305337727,84890853024341283),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,752,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(11558711371827932,12238635570170752),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 11, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (113,756,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,7074237752028440),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 1, 3, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,757,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,757,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,7074237752028440),(18357953355256127,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(18357953355256127,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(18357953355256127,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(18357953355256127,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(18357953355256127,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7, 12]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(0,3537118876014220),(18357953355256127,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(74279496396298625,75458536021636699),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,758,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B025
