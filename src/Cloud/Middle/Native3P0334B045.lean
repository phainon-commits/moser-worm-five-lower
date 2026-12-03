import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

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

def boxR00R : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (334,1756,6,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,6,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (334,1756,7,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,7,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (334,1756,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (334,1756,8,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,8,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (334,1756,9,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,9,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (334,1756,10,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,10,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LRR : native3View.lookup (334,1756,11,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,11,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (334,1756,12,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,12,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (334,1756,13,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,13,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (334,1756,14,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,14,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (334,1756,15,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,15,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (334,1756,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (334,1756,16,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,16,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (334,1756,17,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,17,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (334,1756,18,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,18,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (334,1756,19,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,19,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (334,1756,20,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,20,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (334,1756,21,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,21,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,1756,22,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1756,22,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,1756,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (334,1762,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1762,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (334,1762,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1762,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RRL : native3View.lookup (334,1762,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1762,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (334,1762,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1762,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1762,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (334,1762,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1762,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,3229080932824645),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,1762,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1762,5,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,1762,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨39954427959701760,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23540180736374528,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨210061723528192,[8, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4833198413075712,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨3519725205247744,[2, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (334,1765,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1765,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (334,1765,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1765,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨39954427959701760,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23540180736374528,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨210061723528192,[8, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4833198413075712,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨3519725205247744,[2, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (334,1765,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1765,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (334,1765,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1765,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1765,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨5331457511617792,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨144251881325824,[4, 12, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32690164469179136,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1499058603711488,[8, 10, 1, 6, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3450753127717376,[2, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10282395523343104,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7823573135649280,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10835939785383936,[0, 2, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,9432317002704587),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 6, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1776,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1791,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (334,1791,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1791,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (334,1791,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1791,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 0 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 0 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 0 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,1791,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (334,1791,2,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1791,2,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,1791,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1791,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (334,1791,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1791,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (334,1791,4,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1791,4,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 0 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,4305441243766194),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,1791,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (334,1791,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1791,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-6119317785085377),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1791,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13RLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,3537118876014220),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(3537118876014220,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (334,1793,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1793,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(0,7074237752028440),(0,1359848396685639),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,1793,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6119317785085377,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(0,1359848396685639),(0,2152720621883097),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (334,1793,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1793,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(10611356628042660,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6119317785085377,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6119317785085377,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1793,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,0) .done .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1794,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B045
