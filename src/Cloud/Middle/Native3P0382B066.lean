import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B066
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LLL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (382,8065,12,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,12,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (382,8065,13,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,13,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR00LRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (382,8065,14,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,14,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (382,8065,15,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,15,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,8065,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR01LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR01RLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (382,8065,16,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,16,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (382,8065,17,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,17,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR01RRL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (382,8065,18,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,18,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (382,8065,19,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,19,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (382,8065,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,8065,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03LLL : native3View.lookup (382,8065,20,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,20,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (382,8065,21,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,21,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR03LRL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (382,8065,22,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,22,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,8065,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04RLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (382,8065,23,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,23,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (382,8065,24,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,24,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04RRL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RRL : native3View.lookup (382,8065,25,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,25,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (382,8065,26,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8065,26,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (382,8065,7,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,8071,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR06LRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR06LRL : native3View.lookup (382,8071,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8071,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR06LRR : native3View.lookup (382,8071,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8071,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,8071,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,8072,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,8072,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR09LLL : native3View.lookup (382,8072,5,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8072,5,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR09LRL : native3View.lookup (382,8072,6,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8072,6,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR09LRR : native3View.lookup (382,8072,7,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8072,7,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,8072,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR10LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR10LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR10LLR : native3View.lookup (382,8075,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR10LRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR10LRR : native3View.lookup (382,8075,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR10RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR10RLR : native3View.lookup (382,8075,2,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,2,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,8075,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR11RRL : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,8075,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR12LLL : native3View.lookup (382,8075,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR12LRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR12LRL : native3View.lookup (382,8075,4,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,4,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR12RLL : native3View.lookup (382,8075,5,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,5,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR12RRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR12RRL : native3View.lookup (382,8075,6,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,6,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,8075,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,8075,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR14RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR14RRL : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR14RRL : native3View.lookup (382,8075,7,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8075,7,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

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

theorem source_R14 : hybridView.lookup (382,8075,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,8076,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B066
