import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B074
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(0,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR00L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR00LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR00LLL : native3View.lookup (366,11004,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR00LLR : native3View.lookup (366,11004,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,11004,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR01L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR01LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR01LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR01LLL : native3View.lookup (366,11004,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR01LLR : native3View.lookup (366,11004,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 11, 4, 12]⟩,(.cut 3 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR01RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR01RLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR01RLL : native3View.lookup (366,11004,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR01RLR : native3View.lookup (366,11004,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR01RRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 5, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 5, 11, 6, 4, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (366,11004,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR02LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 4, 0]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 5, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,11004,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR03L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR03LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR03LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

theorem exactR03LRR : native3View.lookup (366,11004,6,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,6,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR03RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR03RRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 5, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,11004,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR04L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR04LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR04LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,11004,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR05L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR05LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR05LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR05LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

theorem exactR05LRL : native3View.lookup (366,11004,7,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,7,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,17221764975064777)]

def boxR05RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def boxR05RLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR05RLL : native3View.lookup (366,11004,8,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,8,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(0,8610882487532388)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR05RRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

theorem exactR05RRL : native3View.lookup (366,11004,9,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11004,9,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,11004,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR06L : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR06LL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR06LLL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR06LLR : native3View.lookup (366,11006,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11006,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR06LRL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR06LRR : native3View.lookup (366,11006,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11006,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,11006,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR07L : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR07LLL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR07LLR : native3View.lookup (366,11006,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11006,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR07LRL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR07LRL : native3View.lookup (366,11006,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11006,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR07LRR : native3View.lookup (366,11006,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11006,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR07RL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 5, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR07RRL : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,4716158501352293),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777)]

theorem exactR07RRR : native3View.lookup (366,11006,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11006,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,11006,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR08LLL : native3View.lookup (366,11008,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR08LLR : native3View.lookup (366,11008,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR08RLL : native3View.lookup (366,11008,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR08RLR : native3View.lookup (366,11008,3,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,3,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

theorem exactR08RRR : native3View.lookup (366,11008,4,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,4,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,11008,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,21757574346970226),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 5, 6, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,11008,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR10LLL : native3View.lookup (366,11008,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(0,10878787173485113),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR10RLL : native3View.lookup (366,11008,6,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,6,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 5, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

theorem exactR10RRL : native3View.lookup (366,11008,7,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11008,7,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,11008,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR11L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR11LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR11LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR11LLL : native3View.lookup (366,11010,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11010,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR11LLR : native3View.lookup (366,11010,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11010,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,11010,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR12L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR12LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR12LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR12LLL : native3View.lookup (366,11010,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11010,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR12LLR : native3View.lookup (366,11010,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11010,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR12RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR12RLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR12RLL : native3View.lookup (366,11010,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11010,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

theorem exactR12RLR : native3View.lookup (366,11010,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11010,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def boxR12RRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

theorem exactR12RRR : native3View.lookup (366,11010,6,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,11010,6,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,11010,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,21757574346970226),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR13L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR13LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 5, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,11010,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,21757574346970226),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR14L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR14LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def boxR14LRL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR14RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 8, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,11010,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR15L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def boxR15LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def boxR15LLL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,42445426512170641),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(42445426512170641,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4]⟩,.terminal⟩] (.branch (0,0) .done (.branch (2,0) (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done)) .done))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(28296951008113761,56593902016227522),(0,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(-10878787173485114,0),(0,17221764975064777)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,11010,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B074
