import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1808,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,1808,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (334,1808,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1808,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(10611356628042660,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,15327515129394953),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,1808,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1809,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,1810,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LL : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LLL : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (334,1811,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1811,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (334,1811,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1811,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(10611356628042660,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-1019886297514230),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1811,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LL : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR06LLL : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (334,1812,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1812,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (334,1812,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1812,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(10611356628042660,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(15327515129394953,16506554754733027),(159170349420639905,160054629139643460),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1019886297514230,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1812,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1813,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(0,7074237752028440),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,1813,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,1813,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RLL : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,10611356628042660),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (334,1813,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1813,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(14148475504056880,16506554754733027),(160054629139643460,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1813,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RLL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,3537118876014220),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (334,1814,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (334,1814,5,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,5,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(0,3537118876014220),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (334,1814,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (334,1814,7,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,7,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,1814,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (334,1814,8,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,8,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (334,1814,9,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,9,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (334,1814,10,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,10,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1814,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (334,1814,12,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,12,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (334,1814,13,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,13,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (334,1814,14,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,14,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (334,1814,15,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1814,15,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,1814,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(159170349420639905,160938908858647015),(0,7074237752028440),(6799241983428195,8159090380113834),(0,2152720621883097),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(159170349420639905,160938908858647015),(0,7074237752028440),(6799241983428195,8159090380113834),(0,2152720621883097),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(16506554754733027,18864634005409174),(159170349420639905,160938908858647015),(0,7074237752028440),(6799241983428195,8159090380113834),(0,2152720621883097),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1815,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(0,2152720621883097),(-1359848396685640,-679924198342820),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(0,2152720621883097),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(159170349420639905,160938908858647015),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(0,2152720621883097),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1815,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B047
