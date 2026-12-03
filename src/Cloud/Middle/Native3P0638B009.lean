import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR00RLL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (638,2083,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR01RLL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (638,2083,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (2,0) .done .done)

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

theorem source_R02 : hybridView.lookup (638,2083,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (638,2083,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR04RLL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (638,2083,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2083,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (638,2083,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(14148475504056880,16506554754733027),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,2083,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06RL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06RLL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,2084,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07RL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR07RLL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (638,2084,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2084,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,2084,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08RL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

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

theorem source_R08 : hybridView.lookup (638,2084,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 11, 4, 6]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09RL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 11, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,2084,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (0,1) (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done) .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,2084,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR11RL : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(16506554754733027,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,2084,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 0 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (638,2086,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,18864634005409174),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 5, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,2086,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR14L : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR14LL : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR14LLL : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(0,2152720621883097),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (638,2094,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2094,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR14LRL : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(0,2152720621883097),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(2152720621883097,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (638,2094,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2094,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,2094,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR15L : Box := [(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (638,2094,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2094,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,2094,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B009
