import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B062
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (880,10235,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (880,10235,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 0 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (880,10235,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 0 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (880,10235,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,10235,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (880,10235,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (880,10235,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 0 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (880,10235,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (880,10235,7,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,7,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,10235,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (880,10235,8,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,8,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (880,10235,9,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,9,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (880,10235,10,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,10,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (880,10235,11,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,11,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 0 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,10235,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (880,10235,12,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,12,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 0 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,10235,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (880,10235,13,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,13,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (880,10235,14,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,14,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 0 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (880,10235,15,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,15,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (880,10235,16,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,16,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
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

theorem source_R04 : hybridView.lookup (880,10235,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (880,10235,17,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,17,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (880,10235,18,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,18,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 0 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (880,10235,19,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,19,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (880,10235,20,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,20,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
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

theorem source_R05 : hybridView.lookup (880,10235,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (880,10235,21,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,21,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (880,10235,22,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,22,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (880,10235,23,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,23,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (880,10235,24,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,24,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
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

theorem source_R06 : hybridView.lookup (880,10235,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (880,10235,25,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,25,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (880,10235,26,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,26,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (880,10235,27,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,27,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨14916752842880512,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 7 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨57140841195047424,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 4 10 true (.side 4 true) (.cut 3 6 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (880,10235,28,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10235,28,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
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

theorem source_R07 : hybridView.lookup (880,10235,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨54719497470150656,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13500620020470016,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1603617143869696,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1258082533508608,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨975776869928960,[7, 1, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨54719497470150656,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13500620020470016,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1603617143869696,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1258082533508608,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨975776869928960,[7, 1, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (880,10255,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10255,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨54719497470150656,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13500620020470016,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1603617143869696,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1258082533508608,[2, 7, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨975776869928960,[7, 1, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,10255,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨44219538147532800,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13681374990049792,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6257195385189376,[7, 1, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7899485515155968,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨44219538147532800,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13681374990049792,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6257195385189376,[7, 1, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7899485515155968,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨44219538147532800,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13681374990049792,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6257195385189376,[7, 1, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7899485515155968,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR09RRR : native3View.lookup (880,10257,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10257,0,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,10257,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (880,10282,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (880,10282,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done))

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (880,10282,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,10282,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (880,10282,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (880,10282,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,10282,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (880,10282,5,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,5,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done .done))

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,10282,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (880,10282,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (880,10282,7,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,7,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,10282,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (880,10282,8,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,8,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (880,10282,9,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,9,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (880,10282,10,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,10,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,10282,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (880,10282,11,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,11,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (880,10282,12,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,12,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (880,10282,13,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,13,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (880,10282,14,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,10282,14,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,10282,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B062
