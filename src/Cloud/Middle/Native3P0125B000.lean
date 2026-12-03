import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0125B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]

def boxR00L : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR00LLL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LRL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(0,4305441243766194),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done) .done) .done)))

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (125,9,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(125,9,0,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,3) (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (125,9,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]

def boxR01L : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (125,9,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]

def boxR02L : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]

def boxR02LL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR02LRL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,4305441243766194),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR02LRR : native3View.lookup (125,9,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(125,9,1,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR02RL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (125,9,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(-8610882487532389,0)]

def boxR03L : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def boxR03LRL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(0,5439393586742556),(0,4305441243766194),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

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

def boxR03R : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (125,9,3,0) = some boxR03 := by native_decide
end FifthStrict.CloudMiddle.Native3P0125B000
