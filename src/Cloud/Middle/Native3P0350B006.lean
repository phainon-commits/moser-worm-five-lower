import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0350B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR00LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (350,761,12,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,12,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (0,1) .done .done) .done) .done)) .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (350,761,13,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,13,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (350,761,14,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,14,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (350,761,15,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,15,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (350,761,16,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,16,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00RRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (350,761,17,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,17,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (350,761,18,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,18,0),boxR00RRR,exactR00RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (350,761,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (350,761,19,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,19,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (350,761,20,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,20,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01RRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (350,761,21,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,21,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (350,761,22,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,22,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (350,761,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (350,761,23,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,23,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (350,761,24,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,24,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR02LRL : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (350,761,25,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,25,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02RL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02RLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (350,761,26,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,26,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (350,761,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (350,761,27,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,27,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (350,761,28,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,28,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RRL : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (350,761,29,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,29,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (350,761,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def boxR04LLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (350,761,30,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,30,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04RLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (350,761,31,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,31,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (350,761,32,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,32,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (350,761,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (350,761,33,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,33,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (350,761,34,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,34,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RRL : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (350,761,35,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,35,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (350,761,36,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,761,36,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (350,761,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR06RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR06RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR06RRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR06RRL : native3View.lookup (350,765,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (350,765,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (350,765,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR07RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR07RRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR07RRL : native3View.lookup (350,765,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (350,765,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (350,765,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR08RL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR08RLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR08RLL : native3View.lookup (350,765,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (350,765,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (350,765,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR09RL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR09RLL : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (350,765,6,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,6,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (350,765,7,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,765,7,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(16506554754733027,18864634005409174),(162707468296654125,169781706048682566),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (350,765,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(0,2719696793371278),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10RRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR10RRL : native3View.lookup (350,789,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,789,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(14148475504056880,18864634005409174),(162707468296654125,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (350,789,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 6, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 6, 7]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 6, 7]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (350,789,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR12RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR12RLL : native3View.lookup (350,936,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,936,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (350,936,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,936,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (350,936,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR13LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 4 7 true (.side 6 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (350,936,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,9432317002704587),(113187804032455044,141484755040568805),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR14RL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR14RLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

theorem exactR14RLL : native3View.lookup (350,1034,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,1034,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

theorem exactR14RLR : native3View.lookup (350,1034,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,1034,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR14RRL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

theorem exactR14RRL : native3View.lookup (350,1034,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,1034,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

theorem exactR14RRR : native3View.lookup (350,1034,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,1034,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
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

theorem source_R14 : hybridView.lookup (350,1034,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(141484755040568805,169781706048682566),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,9432317002704587),(141484755040568805,169781706048682566),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,9432317002704587),(141484755040568805,169781706048682566),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR15RL : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR15RLL : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,9432317002704587),(141484755040568805,155633230544625685),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

theorem exactR15RLR : native3View.lookup (350,1034,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,1034,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,9432317002704587),(155633230544625685,169781706048682566),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def boxR15RRL : Box := [(0,9432317002704587),(155633230544625685,169781706048682566),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,9432317002704587),(155633230544625685,169781706048682566),(0,7074237752028440),(0,2719696793371278),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388)]

theorem exactR15RRR : native3View.lookup (350,1034,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,1034,5,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (350,1034,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0350B006
