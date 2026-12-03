import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0332B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00LLL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR00LLL : native3View.lookup (332,34,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (332,34,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00RLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (332,34,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (332,34,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (332,34,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01LL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01LLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR01LLR : native3View.lookup (332,34,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01RLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (332,34,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 6, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (332,34,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02LL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02LLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR02LLL : native3View.lookup (332,34,6,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,6,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR02LLR : native3View.lookup (332,34,7,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,7,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02LRL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (332,34,8,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,8,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR02RLL : native3View.lookup (332,34,9,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,9,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (332,34,10,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,10,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02RRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (332,34,11,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,11,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (332,34,12,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,34,12,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (332,34,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,28296951008113761),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR03LLL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

theorem exactR03LLL : native3View.lookup (332,95,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,95,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (332,95,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,95,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)))

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (332,95,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,95,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)) .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (332,95,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,28296951008113761),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))) .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (332,95,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,95,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,2719696793371278),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (332,95,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 3, 1, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 3, 1, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (332,164,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (332,164,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,164,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (332,164,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,164,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (332,164,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 6, 7, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (332,164,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,164,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (332,164,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (332,185,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 4, 7]⟩,(.cut 4 8 true (.side 10 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (332,208,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR10L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(0,1359848396685639),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (332,295,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (332,299,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (332,299,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR13RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR13RLL : native3View.lookup (332,299,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,299,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (332,299,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (332,317,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (332,317,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(332,317,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (332,317,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0332B000
