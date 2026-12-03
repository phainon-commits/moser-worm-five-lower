import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0590B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00LLR : native3View.lookup (590,29,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,29,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 8, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00LRR : native3View.lookup (590,29,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,29,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,0) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (590,29,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR01LL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR01LLL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR01LLL : native3View.lookup (590,33,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,33,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR01LLR : native3View.lookup (590,33,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,33,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR01LRL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR01LRR : native3View.lookup (590,33,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,33,2,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR01RLL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 3, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4, 5, 6]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]

def boxR01RRL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR01RRR : native3View.lookup (590,33,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,33,3,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (590,33,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LLL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,0) .done (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RLL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR02RLR : native3View.lookup (590,40,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,40,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR02RRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR02RRL : native3View.lookup (590,40,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,40,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR02RRR : native3View.lookup (590,40,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,40,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (590,40,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LLL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 5, 4, 6, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done) .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LRL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR03LRR : native3View.lookup (590,40,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,40,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨11052172874284032,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨3430613148274944,[1, 5, 4, 6, 0, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16264536894180096,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨30893007195203840,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10417263925985024,[7, 3, 1, 4, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 4, 6]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (590,40,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04LLR : native3View.lookup (590,43,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,43,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨27711422711238912,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨10031083380843008,[0, 2, 3, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21776882828773888,[7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12538205117072128,[7, 3, 1, 4, 0]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,3) .done .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR04RLL : native3View.lookup (590,43,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,43,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04RLR : native3View.lookup (590,43,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,43,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(14148475504056880,28296951008113761),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨27711422711238912,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨10031083380843008,[0, 2, 3, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21776882828773888,[7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12538205117072128,[7, 3, 1, 4, 0]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,3) .done .done))

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (590,43,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(28296951008113761,56593902016227522),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,0),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(28296951008113761,42445426512170641),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,0),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(28296951008113761,42445426512170641),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 5, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(28296951008113761,42445426512170641),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨27711422711238912,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨10031083380843008,[0, 2, 3, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21776882828773888,[7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨12538205117072128,[7, 3, 1, 4, 0]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,3) .done .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(42445426512170641,56593902016227522),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,0),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (590,43,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (590,49,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (590,49,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (590,49,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06RRR : native3View.lookup (590,49,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (590,49,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07RLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07RLL : native3View.lookup (590,49,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07RLR : native3View.lookup (590,49,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RRL : native3View.lookup (590,49,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (590,49,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (590,49,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08LRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (590,49,8,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,8,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (590,49,9,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,9,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (590,49,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (590,49,10,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,10,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (590,49,11,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,11,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 11, 4, 5, 6]⟩,(.cut 1 9 true (.side 7 true) (.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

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

def boxR09R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09RLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (590,49,12,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,12,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (590,49,13,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,13,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (590,49,14,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,14,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RRR : native3View.lookup (590,49,15,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,15,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (590,49,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (590,49,16,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,16,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR10LRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (590,49,17,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,17,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10RRR : native3View.lookup (590,49,18,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,18,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (590,49,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (590,49,19,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,19,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (590,49,20,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,20,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR11LRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (590,49,21,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,21,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (590,49,22,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,22,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done))

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11RRR : native3View.lookup (590,49,23,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,23,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (590,49,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR12LLR : native3View.lookup (590,49,24,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,24,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12LRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12LRR : native3View.lookup (590,49,25,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,25,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (590,49,26,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,26,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨29673521106152960,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28881646461129216,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8482900687244032,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5019525783401728,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RRR : native3View.lookup (590,49,27,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,27,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (590,49,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (590,49,28,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,28,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13LLR : native3View.lookup (590,49,29,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,29,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (590,49,30,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,30,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (590,49,31,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,31,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RLL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13RLR : native3View.lookup (590,49,32,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,32,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (590,49,33,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,33,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(14148475504056880,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13RRR : native3View.lookup (590,49,34,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,49,34,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (590,49,7,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LLL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (590,52,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (590,52,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14RLL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14RLL : native3View.lookup (590,52,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR14RLR : native3View.lookup (590,52,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (590,52,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LLL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (590,52,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (590,52,5,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,5,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15RLL : native3View.lookup (590,52,6,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,6,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (590,52,7,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(590,52,7,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (590,52,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0590B000
