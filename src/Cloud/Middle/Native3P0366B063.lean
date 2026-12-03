import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B063
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR00L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,0),(0,8610882487532388)]

def boxR00RL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,9830,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (366,9840,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9840,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (366,9840,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9840,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LRL : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (366,9840,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9840,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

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

def boxR01R : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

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

theorem source_R01 : hybridView.lookup (366,9840,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (366,9842,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9842,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(14148475504056880,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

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

theorem source_R02 : hybridView.lookup (366,9842,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨41423922953019136,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨7820041757818624,[6, 4, 7, 0, 8, 2, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12609193202670592,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10204436124419584,[0, 8, 2, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(0,9432317002704587),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨41423922953019136,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨7820041757818624,[6, 4, 7, 0, 8, 2, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12609193202670592,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10204436124419584,[0, 8, 2, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,9852,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨41423922953019136,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨7820041757818624,[6, 4, 7, 0, 8, 2, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12609193202670592,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10204436124419584,[0, 8, 2, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (366,9852,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9852,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (366,9852,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9852,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,9852,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR05LL : Box := [(0,9432317002704587),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨41423922953019136,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨7820041757818624,[6, 4, 7, 0, 8, 2, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12609193202670592,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10204436124419584,[0, 8, 2, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done)))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,9852,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨41423922953019136,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨7820041757818624,[6, 4, 7, 0, 8, 2, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12609193202670592,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10204436124419584,[0, 8, 2, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (366,9852,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9852,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(21222713256085320,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,9852,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (366,9861,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9861,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (366,9861,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9861,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (366,9861,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9861,2,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,9861,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LLL : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (366,9861,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9861,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(21222713256085320,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,18864634005409174),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,9861,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (366,9862,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9862,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09LRL : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (366,9862,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9862,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 4, 12, 9]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,9862,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,21222713256085320),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(21222713256085320,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,9862,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (366,9872,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,0,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,9872,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LLL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR12LLL : native3View.lookup (366,9872,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12LLR : native3View.lookup (366,9872,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LRL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (366,9872,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12LRR : native3View.lookup (366,9872,4,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,4,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,9872,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13LLL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LLR : native3View.lookup (366,9872,5,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,5,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(21222713256085320,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 0]⟩,(.cut 1 6 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,9872,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14LLL : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (366,9872,6,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,6,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (366,9872,7,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9872,7,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(21222713256085320,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,9872,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,7074237752028440),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LLL : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,7074237752028440),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (366,9873,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9873,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,7074237752028440),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (366,9873,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9873,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (366,9873,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9873,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(145021873916583025,148558992792597245),(0,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,9873,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B063
