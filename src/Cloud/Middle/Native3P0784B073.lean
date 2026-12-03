import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B073
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,11001,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (784,11001,8,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11001,8,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,11001,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,11001,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,11001,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (784,11002,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (784,11002,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,11002,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (784,11002,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (784,11002,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,11002,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (784,11002,4,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,4,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (784,11002,5,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,5,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (784,11002,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,11002,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (784,11002,7,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,7,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (784,11002,8,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,8,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,11002,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (784,11002,9,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,9,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (784,11002,10,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,10,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,11002,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (784,11002,11,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,11,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (784,11002,12,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,12,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (784,11002,13,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,13,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,11002,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,11002,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (784,11002,14,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11002,14,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,11002,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨22551704835758592,[7, 10, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8901453514834944,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3365856069256960,[11, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23844113984120576,[12, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨11533909983111936,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1860555650844928,[6, 2, 7, 10, 1, 11, 8, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (784,11008,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11008,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨22551704835758592,[7, 10, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8901453514834944,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3365856069256960,[11, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23844113984120576,[12, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨11533909983111936,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1860555650844928,[6, 2, 7, 10, 1, 11, 8, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨22551704835758592,[7, 10, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8901453514834944,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3365856069256960,[11, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23844113984120576,[12, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨11533909983111936,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1860555650844928,[6, 2, 7, 10, 1, 11, 8, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done .done))

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,11008,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨40538305767295232,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3311128848653824,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3997484881812736,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6419022060505856,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5871817175324672,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11919835304335616,[7, 1, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (784,11012,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11012,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨40538305767295232,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3311128848653824,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3997484881812736,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6419022060505856,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5871817175324672,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11919835304335616,[7, 1, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (784,11012,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11012,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨40538305767295232,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3311128848653824,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3997484881812736,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6419022060505856,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5871817175324672,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11919835304335616,[7, 1, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,11012,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨2573790517332480,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23684682098860288,[6, 2, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7818438472434688,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16443760989464064,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21536921959836416,[6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR14LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨2573790517332480,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23684682098860288,[6, 2, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7818438472434688,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16443760989464064,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21536921959836416,[6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 0 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,11017,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨20450269644418560,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨15700557169890304,[6, 2, 7, 10, 1, 11, 3, 5, 0]⟩,.terminal⟩,⟨⟨13653725111843072,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨12406937243742208,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨9846104868033792,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (2,2) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)))))) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨20450269644418560,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨15700557169890304,[6, 2, 7, 10, 1, 11, 3, 5, 0]⟩,.terminal⟩,⟨⟨13653725111843072,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨12406937243742208,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨9846104868033792,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))))) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(8842797190035550,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR15RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(8842797190035550,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨20450269644418560,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨15700557169890304,[6, 2, 7, 10, 1, 11, 3, 5, 0]⟩,.terminal⟩,⟨⟨13653725111843072,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨12406937243742208,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨9846104868033792,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(8842797190035550,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR15RRR : native3View.lookup (784,11019,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11019,0,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,11019,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B073
