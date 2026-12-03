import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0081B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLL : native3View.lookup (81,225,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (81,225,5,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,5,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRL : native3View.lookup (81,225,6,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,6,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (81,225,7,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,7,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (81,225,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01LLL : native3View.lookup (81,225,8,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,8,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01LLR : native3View.lookup (81,225,9,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,9,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01LRL : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (81,225,10,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,10,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLL : native3View.lookup (81,225,11,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,11,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (81,225,12,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,12,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (81,225,13,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,13,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (81,225,14,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,225,14,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (81,225,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (81,245,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LLR : native3View.lookup (81,245,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02LRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (81,245,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (81,245,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR02RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (81,245,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (81,245,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (81,245,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (81,245,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,245,7,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (81,245,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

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

def boxR03LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (81,248,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,248,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (81,248,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (81,248,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,248,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (81,248,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,248,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (81,248,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,248,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (81,248,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 1, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (81,248,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (81,248,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (81,248,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (81,248,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (81,248,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 6 .terminal)⟩] .done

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

theorem source_R10 : hybridView.lookup (81,248,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (81,249,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (81,249,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,249,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (81,249,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,249,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (81,249,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,249,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (81,249,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (81,249,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (81,249,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (81,253,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,253,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (81,253,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,253,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (81,253,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0081B008
