import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR00RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (366,8775,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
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

theorem source_R00 : hybridView.lookup (366,8775,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR01RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (366,8775,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (366,8775,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR01RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (366,8775,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (366,8775,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,4,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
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

theorem source_R01 : hybridView.lookup (366,8775,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) (.branch (0,3) (.branch (2,1) .done .done) .done) .done))) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 6, 7]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,8775,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR03LLL : native3View.lookup (366,8775,5,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,5,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR03LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR03LRL : native3View.lookup (366,8775,6,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,6,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,8775,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (366,8775,7,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,7,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (366,8775,8,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,8,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,8775,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (366,8775,9,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,9,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def boxR05LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (366,8775,10,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,10,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (366,8775,11,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8775,11,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,8775,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

theorem exactR06RLL : native3View.lookup (366,8787,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8787,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def boxR06RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,8787,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,8798,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) .done .done)))) .done))

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (366,8798,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8798,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,8798,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (366,8798,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8798,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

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

def boxR09R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,8798,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,3) .done (.branch (0,3) .done .done)))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,8798,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR11LLR : native3View.lookup (366,8798,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8798,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,8798,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (0,1) .done .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (366,8798,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8798,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(12916323731298582,17221764975064777),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,8798,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR13LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR13RRR : native3View.lookup (366,8821,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8821,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,8821,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR14LLR : native3View.lookup (366,8821,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8821,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR14LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR14LRR : native3View.lookup (366,8821,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8821,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR14RLR : native3View.lookup (366,8821,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8821,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,8821,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def boxR15RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,1076360310941548)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,8869,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B050
