import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B084
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done .done)))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,2134,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (113,2134,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (113,2134,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (113,2134,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,2134,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,2134,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (113,2134,3,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,3,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (113,2134,4,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,4,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RLL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (113,2134,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,2134,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 1, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (113,2134,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 1, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,2134,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (113,2134,7,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,7,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR05RLL : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR05RLL : native3View.lookup (113,2134,8,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2134,8,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(68384298269608258,70742377520284405),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,2134,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (113,2146,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2146,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (113,2146,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2146,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,2146,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (113,2146,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2146,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (113,2146,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2146,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,2146,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR08LLR : native3View.lookup (113,2146,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2146,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RLL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (113,2146,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2146,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,2146,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨15504998667436032,[7, 12, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 0 6 true (.side 12 true) (.cut 1 3 true (.side 0 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal)) .terminal)⟩,⟨⟨20927411678201088,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6438789174426368,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14657152049182464,[8, 5, 10, 3, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9539619501305088,[1, 3, 7, 12, 0, 9, 8, 2, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4989622967376896,[3, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,2154,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (113,2155,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2155,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,2155,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (113,2155,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2155,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 11, 7]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,2155,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨21794836192639744,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨21472478269015552,[7, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15217389210772736,[10, 11, 7, 12, 0, 9, 2, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12765238827294720,[7, 0, 9, 2, 5, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨807651538205184,[3, 7, 12, 0, 9, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,2157,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨19984081824436992,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19226246254630144,[3, 7, 12, 0, 9, 2, 5, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17232904535377664,[1, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11384719399272960,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3421037741585920,[3, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨808604282624256,[1, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,2158,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨19984081824436992,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19226246254630144,[3, 7, 12, 0, 9, 2, 5, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17232904535377664,[1, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11384719399272960,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3421037741585920,[3, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨808604282624256,[1, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,2158,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨28663098875050752,[7, 0, 2, 5, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13160381025966336,[7, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨12239310326033664,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨11108777468092416,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6886026342784768,[7, 0, 9, 5, 10, 3]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,2159,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B084
