import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0081B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (81,269,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (81,269,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (81,269,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 1, 3, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (81,269,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (81,269,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LRL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (81,269,4,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,4,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (81,269,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (81,269,6,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,6,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (81,269,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,269,7,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (81,269,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (81,272,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (81,272,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (81,272,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 1, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (81,272,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (81,272,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,4,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (81,272,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (81,272,5,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,5,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done))) .done) .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (81,272,6,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,6,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (81,272,7,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,7,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (81,272,8,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,8,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (81,272,9,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,272,9,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (81,272,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (0,1) .done .done) .done) .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (81,286,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR05LLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR05LLL : native3View.lookup (81,286,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨30224473328399872,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25849724064685056,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6535820716781312,[4, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5849822974433024,[2, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3597752953628672,[0, 2, 1, 6, 7]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR05LRL : native3View.lookup (81,286,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR05LRR : native3View.lookup (81,286,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR05RLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

theorem exactR05RLL : native3View.lookup (81,286,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨30224473328399872,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25849724064685056,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6535820716781312,[4, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5849822974433024,[2, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3597752953628672,[0, 2, 1, 6, 7]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR05RRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))) .done)

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

theorem exactR05RRR : native3View.lookup (81,286,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (81,286,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR06LLL : native3View.lookup (81,286,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨30224473328399872,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25849724064685056,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6535820716781312,[4, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5849822974433024,[2, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3597752953628672,[0, 2, 1, 6, 7]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR06LRL : native3View.lookup (81,286,6,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,6,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR06LRR : native3View.lookup (81,286,7,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(81,286,7,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR06RLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨30224473328399872,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25849724064685056,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6535820716781312,[4, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5849822974433024,[2, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3597752953628672,[0, 2, 1, 6, 7]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,3) .done .done))

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (81,286,2,0) = some boxR06 := by native_decide
end FifthStrict.CloudMiddle.Native3P0081B011
