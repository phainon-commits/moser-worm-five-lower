import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0590B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(28296951008113761,56593902016227522),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(28296951008113761,56593902016227522),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(28296951008113761,56593902016227522),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)) .done) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(28296951008113761,56593902016227522),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR00LRL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(28296951008113761,42445426512170641),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(42445426512170641,56593902016227522),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 11, 5, 6]⟩,(.cut 4 6 true (.side 11 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(28296951008113761,56593902016227522),(16318180760227669,21757574346970226),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (590,98,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01LL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (590,112,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,112,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (590,112,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,112,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLL : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (590,112,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,112,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (590,112,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,112,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RRL : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR01RRR : native3View.lookup (590,112,6,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,112,6,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (590,112,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4, 6]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RLL : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (590,112,9,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,112,9,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (590,112,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨40857373002529792,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨12753055833065216,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨18447165202332928,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨40857373002529792,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨12753055833065216,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨18447165202332928,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (590,113,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨40857373002529792,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨12753055833065216,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨18447165202332928,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (590,113,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,113,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done))

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨40857373002529792,[0, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨12753055833065216,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨18447165202332928,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (590,113,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05RL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (590,115,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (590,115,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR07L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR07RL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (590,115,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RL : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨48212289999070976,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11717297286918912,[0, 7, 3, 1, 4, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11007499152956672,[6, 0, 7, 2, 1, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1120507598981376,[5, 6, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (590,115,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR09L : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR09LL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09LLL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR09LLL : native3View.lookup (590,119,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR09LLR : native3View.lookup (590,119,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LRL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR09LRL : native3View.lookup (590,119,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR09LRR : native3View.lookup (590,119,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR09RL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09RLL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR09RLL : native3View.lookup (590,119,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR09RLR : native3View.lookup (590,119,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RRL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR09RRL : native3View.lookup (590,119,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR09RRR : native3View.lookup (590,119,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,7,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (590,119,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR10L : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR10LL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR10LLL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR10LLL : native3View.lookup (590,119,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR10LLR : native3View.lookup (590,119,9,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,9,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR10LRL : native3View.lookup (590,119,10,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,10,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR10LRR : native3View.lookup (590,119,11,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,119,11,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (590,119,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR11L : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR11RL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def boxR11RLL : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 8, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (590,119,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LRL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (590,122,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,122,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR12RRL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12RRL : native3View.lookup (590,122,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,122,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (590,122,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR13LL : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLL : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done .done))

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LLR : native3View.lookup (590,124,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,124,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RLL : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13RLL : native3View.lookup (590,124,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,124,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13RLR : native3View.lookup (590,124,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,124,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,18864634005409174),(261746796825052290,265283915701066510),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (590,124,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (590,126,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,126,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 4, 5]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (590,126,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 3, 1, 4, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 3, 4, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (590,126,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0590B002
