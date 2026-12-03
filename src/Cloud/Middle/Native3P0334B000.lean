import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (334,50,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,50,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (334,50,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,50,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,50,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (334,184,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (334,184,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (334,184,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LRR : native3View.lookup (334,184,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,3,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (334,184,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (334,184,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (334,184,6,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,6,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RRR : native3View.lookup (334,184,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,184,7,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (334,184,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨17779958562544640,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29549797147278848,[3, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9340509026196992,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15387329301907456,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (334,191,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,191,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (334,191,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,191,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02RRL : native3View.lookup (334,191,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,191,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (334,191,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,191,3,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (334,191,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨17779958562544640,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29549797147278848,[3, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9340509026196992,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15387329301907456,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (334,191,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,191,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (334,191,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,191,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (334,191,6,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,191,6,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,191,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (334,193,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,193,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (334,193,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,193,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (334,193,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,193,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (334,193,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,193,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (334,193,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,193,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,193,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,193,5,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,193,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,130873398412526144),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨1022882502067712,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨50076033013139456,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20958678522720768,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (334,198,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,198,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,198,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨1022882502067712,[8, 5, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨50076033013139456,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20958678522720768,[4, 0, 8, 2, 3, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (334,198,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,198,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (334,198,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,205,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR08RLL : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(10611356628042660,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(11790396253380733,14148475504056880),(139716195602561694,141484755040568805),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (334,205,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12, 9]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RLL : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,3537118876014220),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RLR : native3View.lookup (334,214,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,214,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (334,214,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done) .done))))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RLL : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (334,214,1,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,214,1,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,214,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done .done))) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨52493939314024192,[4, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨5313784388877824,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨14249870335025920,[4, 0, 8, 5, 3, 1]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (334,216,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,216,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (334,216,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨52493939314024192,[4, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨5313784388877824,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨14249870335025920,[4, 0, 8, 5, 3, 1]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (334,216,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,216,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (334,216,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (334,217,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,217,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨17878140919453952,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨54179453118473984,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) .done (.branch (0,1) .done .done)))

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,217,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done))))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (334,217,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,217,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨17878140919453952,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨54179453118473984,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) .done (.branch (0,1) .done .done)))

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,217,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (334,221,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,221,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (334,221,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,221,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (334,221,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,221,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (334,221,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,221,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-5439393586742557,-2719696793371279),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (334,221,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,221,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15RRL : native3View.lookup (334,221,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,221,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(0,4305441243766194),(-2719696793371279,0),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (334,221,6,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,221,6,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,221,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B000
