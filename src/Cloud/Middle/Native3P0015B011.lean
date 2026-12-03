import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0015B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(56593902016227522,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00LLL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (15,3769,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (15,3769,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00LRL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 9, 2, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (15,3769,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00RLL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (15,3769,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (15,3769,4,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,4,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR00RRL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR00RRR : native3View.lookup (15,3769,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,5,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (15,3769,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(56593902016227522,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR01LL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR01LRL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (15,3769,6,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,6,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (15,3769,7,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,7,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR01RLL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (15,3769,8,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,8,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR01RRL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (15,3769,9,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,9,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR01RRR : native3View.lookup (15,3769,10,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,10,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (15,3769,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(56593902016227522,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR02LL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR02LLL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (15,3769,11,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,11,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR02LRL : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (15,3769,12,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,12,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(14148475504056880,18864634005409174),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (15,3769,13,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,13,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR02RLL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (15,3769,14,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,14,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,1) .done .done)) .done))

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR02RRL : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (15,3769,15,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,15,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(14148475504056880,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (15,3769,16,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,16,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (15,3769,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR03RLL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (15,3769,17,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,17,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (15,3769,18,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,18,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (15,3769,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR04LL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR04LLL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (15,3769,19,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,19,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR04RLL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (15,3769,20,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,20,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (15,3769,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR05LL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR05LLL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (15,3769,21,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,21,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (15,3769,22,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,22,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR05LRL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (15,3769,23,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,23,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR05RLL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (15,3769,24,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,24,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (15,3769,25,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,25,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def boxR05RRL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (15,3769,26,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,26,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (15,3769,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR06LL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR06LLL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (15,3769,27,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,27,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (15,3769,28,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,28,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR06LRL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (15,3769,29,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,29,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (15,3769,30,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,30,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR06RLL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (15,3769,31,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,31,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (15,3769,32,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,32,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

def boxR06RRL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (15,3769,33,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,33,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR06RRR : native3View.lookup (15,3769,34,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3769,34,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (15,3769,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (15,3777,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (15,3777,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 8]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) (.branch (2,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (15,3844,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR10LLL : native3View.lookup (15,3844,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3844,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (15,3844,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3844,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (15,3844,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,11790396253380733),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 8, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 8, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (15,3912,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,11790396253380733),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (15,3912,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 8]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (15,3954,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) .done .done)))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14LRL : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (15,3954,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (15,3954,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(16506554754733027,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14RLL : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (15,3954,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(16506554754733027,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (15,3954,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR14RRL : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (15,3954,4,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,4,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR14RRR : native3View.lookup (15,3954,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,5,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (15,3954,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15LL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15LLL : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (15,3954,6,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,6,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (15,3954,7,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,7,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def boxR15LRL : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7]⟩,(.cut 3 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (15,3954,8,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,3954,8,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (15,3954,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0015B011
