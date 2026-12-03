import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B086
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (113,2199,8,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,8,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00RRL : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (113,2199,9,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,9,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,2199,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,2216,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (0,0) .done (.branch (0,1) .done .done))) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,2216,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 11, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,2216,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR04RL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR04RLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR04RLL : native3View.lookup (113,2216,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2216,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,2216,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,16998104958570488),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,16998104958570488),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(16318180760227669,16998104958570488),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 6, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,16998104958570488),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,16998104958570488),(-17221764975064777,-15069044353181680),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨24075162728709888,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨18807440098774528,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨10642775544108544,[0, 2, 5, 3, 12]⟩,.terminal⟩,⟨⟨13214702598656768,[0, 9, 2, 5, 3]⟩,.terminal⟩,⟨⟨5317513067678208,[0, 2, 5, 6, 3]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,16998104958570488),(-17221764975064777,-15069044353181680),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (113,2243,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2243,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,16998104958570488),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨24075162728709888,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨18807440098774528,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨10642775544108544,[0, 2, 5, 3, 12]⟩,.terminal⟩,⟨⟨13214702598656768,[0, 9, 2, 5, 3]⟩,.terminal⟩,⟨⟨5317513067678208,[0, 2, 5, 6, 3]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,2243,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨20876774922131200,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨18245838428526592,[0, 2, 5, 3]⟩,.terminal⟩,⟨⟨16243417383068672,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨15851962185957120,[5, 3, 7, 12, 0, 2]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨548006921012480,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨291594197231872,[0, 9, 5, 11, 12]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 3, 12]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RRL : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (113,2249,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2249,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (113,2249,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨20876774922131200,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨18245838428526592,[0, 2, 5, 3]⟩,.terminal⟩,⟨⟨16243417383068672,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨15851962185957120,[5, 3, 7, 12, 0, 2]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨548006921012480,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨291594197231872,[0, 9, 5, 11, 12]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (113,2249,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2249,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 11, 12]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(8159090380113834,10878787173485113),(-4305441243766195,0)]

def boxR07RRL : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (113,2249,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2249,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(8159090380113834,10878787173485113),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 11, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (113,2249,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨51322006543871488,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5045098781075200,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2367030218943488,[8, 5, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13323458494037760,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨51322006543871488,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5045098781075200,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2367030218943488,[8, 5, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13323458494037760,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR08RRL : native3View.lookup (113,2268,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2268,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (113,2268,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2268,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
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

theorem source_R08 : hybridView.lookup (113,2268,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨51322006543871488,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5045098781075200,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2367030218943488,[8, 5, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13323458494037760,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨51322006543871488,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5045098781075200,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2367030218943488,[8, 5, 1, 3, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13323458494037760,[5, 1, 3, 7, 4, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR09RRL : native3View.lookup (113,2268,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2268,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR09RRR : native3View.lookup (113,2268,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2268,3,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,2268,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR10LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (113,2274,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2274,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR10RLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (113,2274,1,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2274,1,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR10RRL : native3View.lookup (113,2274,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2274,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (113,2274,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(9518938776799473,10198862975142293),(-6458161865649292,-4305441243766195),(0,679924198342819),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (113,2274,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR12LL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (113,2275,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2275,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,2275,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (113,2275,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2275,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (113,2275,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2275,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LRL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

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

def boxR13R : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (113,2275,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2275,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (113,2275,4,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2275,4,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR13RRL : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(58951981266903670,60131020892241743),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (113,2275,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10538825074313703),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10538825074313703),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,2279,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (113,2279,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2279,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-5381801554707744),(0,339962099171409),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-5381801554707744),(0,339962099171409),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (113,2279,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2279,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-6458161865649292,-5381801554707744),(0,339962099171409),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10198862975142293,10538825074313703),(-5381801554707744,-4305441243766195),(0,339962099171409),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (113,2279,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B086
