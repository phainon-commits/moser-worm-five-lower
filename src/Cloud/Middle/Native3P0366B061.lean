import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RLL : Box := [(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR00RLR : native3View.lookup (366,9740,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9740,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,16506554754733027),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,9740,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LLL : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (366,9740,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9740,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RLL : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (366,9740,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9740,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,9740,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RLL : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (366,9740,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9740,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,9740,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,9743,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LLL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (366,9743,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9743,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (366,9743,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9743,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR04R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,9743,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,9743,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06LL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,9743,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR07LRL : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR07LRL : native3View.lookup (366,9743,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9743,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,9743,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08LL : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR08LRL : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (366,9743,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9743,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,9743,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LRL : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (366,9743,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9743,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,9743,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨63755271629071872,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨5415031736715264,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨2887290672140800,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,9746,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨63755271629071872,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨5415031736715264,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨2887290672140800,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,9746,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12L : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LL : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LLL : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12LLL : native3View.lookup (366,9746,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9746,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨63755271629071872,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨5415031736715264,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨2887290672140800,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨63755271629071872,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨5415031736715264,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨2887290672140800,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,9746,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13L : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨63755271629071872,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨5415031736715264,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨2887290672140800,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,9746,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR14L : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨63755271629071872,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨5415031736715264,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨2887290672140800,[0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,9746,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,9747,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B061
