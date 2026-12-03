import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR00L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (334,1863,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1863,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (334,1863,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1863,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1863,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (334,1873,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1873,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (334,1873,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1873,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,1873,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (334,1873,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1873,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,1873,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-5439393586742557,0),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1886,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-5439393586742557,0),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04RLL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (334,1886,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1886,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,1886,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (334,1886,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1886,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-2719696793371279,0),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 6, 7, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 1 4 true (.side 4 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1886,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LLL : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨14691203826942976,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨51512763936166656,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨5853626274818304,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LRL : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨14691203826942976,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨51512763936166656,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨5853626274818304,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (334,1887,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1887,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1887,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LLL : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (334,1887,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1887,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (334,1887,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1887,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LRL : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07LRL : native3View.lookup (334,1887,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1887,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (334,1887,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1887,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(14148475504056880,16506554754733027),(160938908858647015,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1887,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LLL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (334,1890,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1890,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (334,1890,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1890,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,1890,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LLL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (334,1890,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1890,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (334,1890,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1890,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RLL : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (334,1890,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1890,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (334,1890,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1890,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,1890,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(0,8610882487532388),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR10L : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(0,8610882487532388),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(0,8610882487532388),(-2719696793371279,-1359848396685640),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1918,0,0) = some boxR10 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B049
