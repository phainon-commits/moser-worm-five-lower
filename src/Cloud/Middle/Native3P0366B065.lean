import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B065
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) .done .done))))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LRL : Box := [(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (366,9904,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9904,0,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(9432317002704587,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,9904,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (366,9905,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9905,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (366,9905,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9905,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LRR : native3View.lookup (366,9905,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9905,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,9905,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02LL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,21222713256085320),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(21222713256085320,28296951008113761),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 0, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,9905,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (366,9911,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9911,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(16506554754733027,18864634005409174),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,9911,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(0,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨27364717454160896,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨44692876583767040,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (366,9918,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9918,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04RLR : native3View.lookup (366,9918,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9918,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,9918,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨27364717454160896,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨44692876583767040,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done)) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,9918,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(0,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨27364717454160896,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨44692876583767040,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,9918,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LLL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (366,9922,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9922,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (366,9922,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9922,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LRL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (366,9922,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9922,2,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,9922,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LLL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (366,9923,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9923,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (366,9923,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9923,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LRL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (366,9923,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9923,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (366,9923,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9923,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,9923,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR09LL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR09LLL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (366,9923,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9923,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 0, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,9923,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10LLL : native3View.lookup (366,9923,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9923,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,9923,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (366,9924,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9924,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (366,9924,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9924,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (366,9924,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9924,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,9924,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,9926,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (366,9926,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,9927,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,153864671106618575),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,9927,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B065
