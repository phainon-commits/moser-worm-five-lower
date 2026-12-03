import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B069
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (366,10113,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10113,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (366,10113,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10113,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (366,10113,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10113,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (366,10113,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10113,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,10113,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (366,10113,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10113,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(21222713256085320,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,10113,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLL : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 12]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (366,10128,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10128,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RL : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLL : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (366,10128,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10128,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(16506554754733027,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,10128,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR03LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR03LRL : native3View.lookup (366,10132,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR03LRR : native3View.lookup (366,10132,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR03RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (1,1) .done .done))) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,0) .done .done) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,10132,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04LRL : native3View.lookup (366,10132,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04LRR : native3View.lookup (366,10132,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04RLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR04RLL : native3View.lookup (366,10132,4,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,4,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR04RLR : native3View.lookup (366,10132,5,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,5,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04RRL : native3View.lookup (366,10132,6,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,6,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04RRR : native3View.lookup (366,10132,7,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10132,7,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,10132,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR05LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR05RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR05RRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,10132,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR06L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 3, 1, 5, 6, 4, 12]⟩,(.cut 2 8 true (.side 3 true) (.cut 4 6 true (.side 4 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR06RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,10132,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR07L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR07LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,10156,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR08L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR08LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,10156,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR09L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR09LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR09LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 11, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,10300,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR10L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR10LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,10300,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR11L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR11LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR11LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 11, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,10300,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨29323148209678336,[6, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10078843066437120,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨26188041739978496,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6467561021833984,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨29323148209678336,[6, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10078843066437120,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨26188041739978496,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6467561021833984,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done (.branch (1,1) .done .done)))

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (366,10378,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10378,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RRL : native3View.lookup (366,10378,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10378,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨29323148209678336,[6, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10078843066437120,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨26188041739978496,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6467561021833984,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,10378,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨29323148209678336,[6, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10078843066437120,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨26188041739978496,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6467561021833984,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨29323148209678336,[6, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10078843066437120,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨26188041739978496,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6467561021833984,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done (.branch (1,1) .done .done)))

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RLR : native3View.lookup (366,10378,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10378,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (366,10378,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10378,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨29323148209678336,[6, 7, 0, 8, 3, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10078843066437120,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨26188041739978496,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨6467561021833984,[3, 1, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,10378,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 6, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨48667520599727360,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨606557182379776,[8, 3, 1, 6, 7, 0]⟩,.terminal⟩,⟨⟨2773947440956416,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨20009568814864384,[2, 3, 1, 6, 7, 0]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LRL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 6, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨48667520599727360,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨606557182379776,[8, 3, 1, 6, 7, 0]⟩,.terminal⟩,⟨⟨2773947440956416,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨20009568814864384,[2, 3, 1, 6, 7, 0]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR14RLL : native3View.lookup (366,10398,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,10398,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨48667520599727360,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨606557182379776,[8, 3, 1, 6, 7, 0]⟩,.terminal⟩,⟨⟨2773947440956416,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨20009568814864384,[2, 3, 1, 6, 7, 0]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 6, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,10398,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨48667520599727360,[4, 0, 2, 8, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨606557182379776,[8, 3, 1, 6, 7, 0]⟩,.terminal⟩,⟨⟨2773947440956416,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨20009568814864384,[2, 3, 1, 6, 7, 0]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(155633230544625685,162707468296654125),(21222713256085320,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,10398,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B069
