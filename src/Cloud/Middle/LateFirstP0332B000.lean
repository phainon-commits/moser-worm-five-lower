import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0332B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (332,34,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01RLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR01RLLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR01RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RLLL : EfficientHigh.check ruleR01RLLL boxR01RLLL = true := by decide +kernel

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLL boxR01RLLL).symm.trans geometryR01RLLL) hit

def boxR01RLLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01RLLRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,1614540466412322),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01RLLRL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RLLRL : EfficientHigh.check ruleR01RLLRL boxR01RLLRL = true := by decide +kernel

theorem areaR01RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRL boxR01RLLRL).symm.trans geometryR01RLLRL) hit

def boxR01RLLRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01RLLRRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01RLLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RLLRRLL : EfficientHigh.check ruleR01RLLRRLL boxR01RLLRRLL = true := by decide +kernel

theorem areaR01RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRLL boxR01RLLRRLL).symm.trans geometryR01RLLRRLL) hit

def boxR01RLLRRLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01RLLRRLR : FullHigh.Rule := .corner [⟨⟨41735328672834560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨30322265365093376,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RLLRRLR : EfficientHigh.check ruleR01RLLRRLR boxR01RLLRRLR = true := by decide +kernel

theorem areaR01RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRLR boxR01RLLRRLR).symm.trans geometryR01RLLRRLR) hit

theorem areaR01RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLRRL 0 hit with left | right
  · exact areaR01RLLRRLL p w left
  · exact areaR01RLLRRLR p w right

def boxR01RLLRRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01RLLRRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RLLRRR : EfficientHigh.check ruleR01RLLRRR boxR01RLLRRR = true := by decide +kernel

theorem areaR01RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRR boxR01RLLRRR).symm.trans geometryR01RLLRRR) hit

theorem areaR01RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLRR 3 hit with left | right
  · exact areaR01RLLRRL p w left
  · exact areaR01RLLRRR p w right

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLR 4 hit with left | right
  · exact areaR01RLLRL p w left
  · exact areaR01RLLRR p w right

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 7 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (332,34,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR02RLLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR02RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RLLL : EfficientHigh.check ruleR02RLLL boxR02RLLL = true := by decide +kernel

theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLL boxR02RLLL).symm.trans geometryR02RLLL) hit

def boxR02RLLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02RLLRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1076360310941548,1614540466412322),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02RLLRL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RLLRL : EfficientHigh.check ruleR02RLLRL boxR02RLLRL = true := by decide +kernel

theorem areaR02RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLRL boxR02RLLRL).symm.trans geometryR02RLLRL) hit

def boxR02RLLRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,1359848396685639),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02RLLRRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR02RLLRRLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RLLRRLL : EfficientHigh.check ruleR02RLLRRLL boxR02RLLRRLL = true := by decide +kernel

theorem areaR02RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLRRLL boxR02RLLRRLL).symm.trans geometryR02RLLRRLL) hit

def boxR02RLLRRLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02RLLRRLR : FullHigh.Rule := .corner [⟨⟨41735328672834560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨30322265365093376,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RLLRRLR : EfficientHigh.check ruleR02RLLRRLR boxR02RLLRRLR = true := by decide +kernel

theorem areaR02RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLRRLR boxR02RLLRRLR).symm.trans geometryR02RLLRRLR) hit

theorem areaR02RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLRRL 0 hit with left | right
  · exact areaR02RLLRRLL p w left
  · exact areaR02RLLRRLR p w right

def boxR02RLLRRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR02RLLRRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RLLRRR : EfficientHigh.check ruleR02RLLRRR boxR02RLLRRR = true := by decide +kernel

theorem areaR02RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLRRR boxR02RLLRRR).symm.trans geometryR02RLLRRR) hit

theorem areaR02RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLRR 3 hit with left | right
  · exact areaR02RLLRRL p w left
  · exact areaR02RLLRRR p w right

theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLR 4 hit with left | right
  · exact areaR02RLLRL p w left
  · exact areaR02RLLRR p w right

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 7 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right

def boxR02RLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (332,34,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03RLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03RLLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLLL : EfficientHigh.check ruleR03RLLL boxR03RLLL = true := by decide +kernel

theorem areaR03RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLL boxR03RLLL).symm.trans geometryR03RLLL) hit

def boxR03RLLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLLR : EfficientHigh.check ruleR03RLLR boxR03RLLR = true := by decide +kernel

theorem areaR03RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLR boxR03RLLR).symm.trans geometryR03RLLR) hit

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLL 5 hit with left | right
  · exact areaR03RLLL p w left
  · exact areaR03RLLR p w right

def boxR03RLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (332,34,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 6, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (332,34,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05RLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05RLLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR05RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RLLL : EfficientHigh.check ruleR05RLLL boxR05RLLL = true := by decide +kernel

theorem areaR05RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLL boxR05RLLL).symm.trans geometryR05RLLL) hit

def boxR05RLLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05RLLRL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,1614540466412322),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05RLLRL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05RLLRL : EfficientHigh.check ruleR05RLLRL boxR05RLLRL = true := by decide +kernel

theorem areaR05RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRL boxR05RLLRL).symm.trans geometryR05RLLRL) hit

def boxR05RLLRR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05RLLRRL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05RLLRRLL : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05RLLRRLL : EfficientHigh.check ruleR05RLLRRLL boxR05RLLRRLL = true := by decide +kernel

theorem areaR05RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRLL boxR05RLLRRLL).symm.trans geometryR05RLLRRLL) hit

def boxR05RLLRRLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05RLLRRLR : FullHigh.Rule := .corner [⟨⟨41735328672834560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨30322265365093376,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05RLLRRLR : EfficientHigh.check ruleR05RLLRRLR boxR05RLLRRLR = true := by decide +kernel

theorem areaR05RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRLR boxR05RLLRRLR).symm.trans geometryR05RLLRRLR) hit

theorem areaR05RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLRRL 0 hit with left | right
  · exact areaR05RLLRRLL p w left
  · exact areaR05RLLRRLR p w right

def boxR05RLLRRR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05RLLRRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05RLLRRR : EfficientHigh.check ruleR05RLLRRR boxR05RLLRRR = true := by decide +kernel

theorem areaR05RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRR boxR05RLLRRR).symm.trans geometryR05RLLRRR) hit

theorem areaR05RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLRR 3 hit with left | right
  · exact areaR05RLLRRL p w left
  · exact areaR05RLLRRR p w right

theorem areaR05RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLR 4 hit with left | right
  · exact areaR05RLLRL p w left
  · exact areaR05RLLRR p w right

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLL 7 hit with left | right
  · exact areaR05RLLL p w left
  · exact areaR05RLLR p w right

def boxR05RLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (332,34,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06RLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06RLLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR06RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLLL : EfficientHigh.check ruleR06RLLL boxR06RLLL = true := by decide +kernel

theorem areaR06RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLL boxR06RLLL).symm.trans geometryR06RLLL) hit

def boxR06RLLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR06RLLRL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1076360310941548,1614540466412322),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR06RLLRL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06RLLRL : EfficientHigh.check ruleR06RLLRL boxR06RLLRL = true := by decide +kernel

theorem areaR06RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLRL boxR06RLLRL).symm.trans geometryR06RLLRL) hit

def boxR06RLLRR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,1359848396685639),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR06RLLRRL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR06RLLRRLL : Box := [(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR06RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06RLLRRLL : EfficientHigh.check ruleR06RLLRRLL boxR06RLLRRLL = true := by decide +kernel

theorem areaR06RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLRRLL boxR06RLLRRLL).symm.trans geometryR06RLLRRLL) hit

def boxR06RLLRRLR : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR06RLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RLLRRLR : EfficientHigh.check ruleR06RLLRRLR boxR06RLLRRLR = true := by decide +kernel

theorem areaR06RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLRRLR boxR06RLLRRLR).symm.trans geometryR06RLLRRLR) hit

theorem areaR06RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLLRRL 0 hit with left | right
  · exact areaR06RLLRRLL p w left
  · exact areaR06RLLRRLR p w right

def boxR06RLLRRR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR06RLLRRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06RLLRRR : EfficientHigh.check ruleR06RLLRRR boxR06RLLRRR = true := by decide +kernel

theorem areaR06RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLLRRR boxR06RLLRRR).symm.trans geometryR06RLLRRR) hit

theorem areaR06RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLLRR 3 hit with left | right
  · exact areaR06RLLRRL p w left
  · exact areaR06RLLRRR p w right

theorem areaR06RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLLR 4 hit with left | right
  · exact areaR06RLLRL p w left
  · exact areaR06RLLRR p w right

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLL 7 hit with left | right
  · exact areaR06RLLL p w left
  · exact areaR06RLLR p w right

def boxR06RLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (332,34,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(0,1076360310941548),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(0,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (332,34,8,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR08RLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR08RLLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR08RLLLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,1614540466412322),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR08RLLLL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLLL : EfficientHigh.check ruleR08RLLLL boxR08RLLLL = true := by decide +kernel

theorem areaR08RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLLL boxR08RLLLL).symm.trans geometryR08RLLLL) hit

def boxR08RLLLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR08RLLLRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR08RLLLRLL : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR08RLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLLRLL : EfficientHigh.check ruleR08RLLLRLL boxR08RLLLRLL = true := by decide +kernel

theorem areaR08RLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLLRLL boxR08RLLLRLL).symm.trans geometryR08RLLLRLL) hit

def boxR08RLLLRLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR08RLLLRLR : FullHigh.Rule := .corner [⟨⟨41735328672834560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨30322265365093376,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLLRLR : EfficientHigh.check ruleR08RLLLRLR boxR08RLLLRLR = true := by decide +kernel

theorem areaR08RLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLLRLR boxR08RLLLRLR).symm.trans geometryR08RLLLRLR) hit

theorem areaR08RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLLRL 0 hit with left | right
  · exact areaR08RLLLRLL p w left
  · exact areaR08RLLLRLR p w right

def boxR08RLLLRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR08RLLLRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLLRR : EfficientHigh.check ruleR08RLLLRR boxR08RLLLRR = true := by decide +kernel

theorem areaR08RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLLRR boxR08RLLLRR).symm.trans geometryR08RLLLRR) hit

theorem areaR08RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLLR 3 hit with left | right
  · exact areaR08RLLLRL p w left
  · exact areaR08RLLLRR p w right

theorem areaR08RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLL 4 hit with left | right
  · exact areaR08RLLLL p w left
  · exact areaR08RLLLR p w right

def boxR08RLLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR08RLLRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,1614540466412322),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR08RLLRL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLRL : EfficientHigh.check ruleR08RLLRL boxR08RLLRL = true := by decide +kernel

theorem areaR08RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRL boxR08RLLRL).symm.trans geometryR08RLLRL) hit

def boxR08RLLRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR08RLLRRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR08RLLRRLL : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR08RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLRRLL : EfficientHigh.check ruleR08RLLRRLL boxR08RLLRRLL = true := by decide +kernel

theorem areaR08RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRRLL boxR08RLLRRLL).symm.trans geometryR08RLLRRLL) hit

def boxR08RLLRRLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR08RLLRRLR : FullHigh.Rule := .corner [⟨⟨41735328672834560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨30322265365093376,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLRRLR : EfficientHigh.check ruleR08RLLRRLR boxR08RLLRRLR = true := by decide +kernel

theorem areaR08RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRRLR boxR08RLLRRLR).symm.trans geometryR08RLLRRLR) hit

theorem areaR08RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRRL 0 hit with left | right
  · exact areaR08RLLRRLL p w left
  · exact areaR08RLLRRLR p w right

def boxR08RLLRRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR08RLLRRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLLRRR : EfficientHigh.check ruleR08RLLRRR boxR08RLLRRR = true := by decide +kernel

theorem areaR08RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRRR boxR08RLLRRR).symm.trans geometryR08RLLRRR) hit

theorem areaR08RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRR 3 hit with left | right
  · exact areaR08RLLRRL p w left
  · exact areaR08RLLRRR p w right

theorem areaR08RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLR 4 hit with left | right
  · exact areaR08RLLRL p w left
  · exact areaR08RLLRR p w right

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLL 7 hit with left | right
  · exact areaR08RLLL p w left
  · exact areaR08RLLR p w right

def boxR08RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (332,34,9,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(0,1076360310941548),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,2719696793371278),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR09RLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR09RLLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR09RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RLLL : EfficientHigh.check ruleR09RLLL boxR09RLLL = true := by decide +kernel

theorem areaR09RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLL boxR09RLLL).symm.trans geometryR09RLLL) hit

def boxR09RLLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR09RLLRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1076360310941548,1614540466412322),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR09RLLRL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RLLRL : EfficientHigh.check ruleR09RLLRL boxR09RLLRL = true := by decide +kernel

theorem areaR09RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLRL boxR09RLLRL).symm.trans geometryR09RLLRL) hit

def boxR09RLLRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,1359848396685639),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR09RLLRRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR09RLLRRLL : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR09RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RLLRRLL : EfficientHigh.check ruleR09RLLRRLL boxR09RLLRRLL = true := by decide +kernel

theorem areaR09RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLRRLL boxR09RLLRRLL).symm.trans geometryR09RLLRRLL) hit

def boxR09RLLRRLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(0,679924198342819),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR09RLLRRLR : FullHigh.Rule := .corner [⟨⟨41735328672834560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨30322265365093376,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RLLRRLR : EfficientHigh.check ruleR09RLLRRLR boxR09RLLRRLR = true := by decide +kernel

theorem areaR09RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLRRLR boxR09RLLRRLR).symm.trans geometryR09RLLRRLR) hit

theorem areaR09RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLLRRL 0 hit with left | right
  · exact areaR09RLLRRLL p w left
  · exact areaR09RLLRRLR p w right

def boxR09RLLRRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR09RLLRRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RLLRRR : EfficientHigh.check ruleR09RLLRRR boxR09RLLRRR = true := by decide +kernel

theorem areaR09RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLRRR boxR09RLLRRR).symm.trans geometryR09RLLRRR) hit

theorem areaR09RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLLRR 3 hit with left | right
  · exact areaR09RLLRRL p w left
  · exact areaR09RLLRRR p w right

theorem areaR09RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLLR 4 hit with left | right
  · exact areaR09RLLRL p w left
  · exact areaR09RLLRR p w right

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLL 7 hit with left | right
  · exact areaR09RLLL p w left
  · exact areaR09RLLR p w right

def boxR09RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (332,34,10,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,1076360310941548),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR10RLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR10RLLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR10RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (0,0) .done .done))))) .done))

theorem geometryR10RLLL : EfficientHigh.check ruleR10RLLL boxR10RLLL = true := by decide +kernel

theorem areaR10RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLL boxR10RLLL).symm.trans geometryR10RLLL) hit

def boxR10RLLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,1359848396685639),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR10RLLRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,1359848396685639),(1076360310941548,1614540466412322),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR10RLLRL : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RLLRL : EfficientHigh.check ruleR10RLLRL boxR10RLLRL = true := by decide +kernel

theorem areaR10RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRL boxR10RLLRL).symm.trans geometryR10RLLRL) hit

def boxR10RLLRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR10RLLRRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR10RLLRRLL : Box := [(14148475504056880,16506554754733027),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR10RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLLRRLL : EfficientHigh.check ruleR10RLLRRLL boxR10RLLRRLL = true := by decide +kernel

theorem areaR10RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRRLL boxR10RLLRRLL).symm.trans geometryR10RLLRRLL) hit

def boxR10RLLRRLR : Box := [(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,679924198342819),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR10RLLRRLR : FullHigh.Rule := .corner [⟨⟨41735328672834560,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨30322265365093376,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RLLRRLR : EfficientHigh.check ruleR10RLLRRLR boxR10RLLRRLR = true := by decide +kernel

theorem areaR10RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRRLR boxR10RLLRRLR).symm.trans geometryR10RLLRRLR) hit

theorem areaR10RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLRRL 0 hit with left | right
  · exact areaR10RLLRRLL p w left
  · exact areaR10RLLRRLR p w right

def boxR10RLLRRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(679924198342819,1359848396685639),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR10RLLRRR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RLLRRR : EfficientHigh.check ruleR10RLLRRR boxR10RLLRRR = true := by decide +kernel

theorem areaR10RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLLRRR boxR10RLLRRR).symm.trans geometryR10RLLRRR) hit

theorem areaR10RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLRR 3 hit with left | right
  · exact areaR10RLLRRL p w left
  · exact areaR10RLLRRR p w right

theorem areaR10RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLLR 4 hit with left | right
  · exact areaR10RLLRL p w left
  · exact areaR10RLLRR p w right

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLL 7 hit with left | right
  · exact areaR10RLLL p w left
  · exact areaR10RLLR p w right

def boxR10RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(2719696793371278,5439393586742556),(1076360310941548,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨44095917600539648,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨27961676437388288,[2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (332,34,11,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(1625559513692602,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (332,34,12,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,0),(4381766809098988,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 3, 1, 4, 7, 12]⟩,(.cut 3 6 true (.side 3 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (332,164,0,0) = some boxR12 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0332B000
