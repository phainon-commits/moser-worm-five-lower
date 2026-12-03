import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0609B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00LRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit

def boxR00LRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00LRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := by decide +kernel

theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit

def boxR00LRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LRRR : EfficientHigh.check ruleR00LRRR boxR00LRRR = true := by decide +kernel

theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRR boxR00LRRR).symm.trans geometryR00LRRR) hit

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 5 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RRRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RRRLL : EfficientHigh.check ruleR00RRRLL boxR00RRRLL = true := by decide +kernel

theorem areaR00RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLL boxR00RRRLL).symm.trans geometryR00RRRLL) hit

def boxR00RRRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRRLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00RRRLRL : EfficientHigh.check ruleR00RRRLRL boxR00RRRLRL = true := by decide +kernel

theorem areaR00RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRL boxR00RRRLRL).symm.trans geometryR00RRRLRL) hit

def boxR00RRRLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRR : EfficientHigh.check ruleR00RRRLRR boxR00RRRLRR = true := by decide +kernel

theorem areaR00RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRR boxR00RRRLRR).symm.trans geometryR00RRRLRR) hit

theorem areaR00RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLR 4 hit with left | right
  · exact areaR00RRRLRL p w left
  · exact areaR00RRRLRR p w right

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRL 8 hit with left | right
  · exact areaR00RRRLL p w left
  · exact areaR00RRRLR p w right

def boxR00RRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 5 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (609,54,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01LRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit

def boxR01LRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (609,54,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02LL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02LRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit

def boxR02LRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02LRRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02LRRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LRRLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LRRLLL : EfficientHigh.check ruleR02LRRLLL boxR02LRRLLL = true := by decide +kernel

theorem areaR02LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLL boxR02LRRLLL).symm.trans geometryR02LRRLLL) hit

def boxR02LRRLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LRRLLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12378143575827809,-12109053498092422),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LRRLLRL : EfficientHigh.check ruleR02LRRLLRL boxR02LRRLLRL = true := by decide +kernel

theorem areaR02LRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLRL boxR02LRRLLRL).symm.trans geometryR02LRRLLRL) hit

def boxR02LRRLLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12109053498092422,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LRRLLRRL : Box := [(56593902016227524,61310060517579817),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12109053498092422,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LRRLLRRL : EfficientHigh.check ruleR02LRRLLRRL boxR02LRRLLRRL = true := by decide +kernel

theorem areaR02LRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLRRL boxR02LRRLLRRL).symm.trans geometryR02LRRLLRRL) hit

def boxR02LRRLLRRR : Box := [(61310060517579817,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12109053498092422,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LRRLLRRRL : Box := [(61310060517579817,66026219018932111),(308613621932240706,309055761791742483),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12109053498092422,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02LRRLLRRRL : EfficientHigh.check ruleR02LRRLLRRRL boxR02LRRLLRRRL = true := by decide +kernel

theorem areaR02LRRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLRRRL boxR02LRRLLRRRL).symm.trans geometryR02LRRLLRRRL) hit

def boxR02LRRLLRRRR : Box := [(61310060517579817,66026219018932111),(309055761791742483,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12109053498092422,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LRRLLRRRRL : Box := [(61310060517579817,66026219018932111),(309055761791742483,309497901651244261),(0,3537118876014220),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12109053498092422,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRRLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LRRLLRRRRL : EfficientHigh.check ruleR02LRRLLRRRRL boxR02LRRLLRRRRL = true := by decide +kernel

theorem areaR02LRRLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLRRRRL boxR02LRRLLRRRRL).symm.trans geometryR02LRRLLRRRRL) hit

def boxR02LRRLLRRRRR : Box := [(61310060517579817,66026219018932111),(309055761791742483,309497901651244261),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12109053498092422,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRRLLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LRRLLRRRRR : EfficientHigh.check ruleR02LRRLLRRRRR boxR02LRRLLRRRRR = true := by decide +kernel

theorem areaR02LRRLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLLRRRRR boxR02LRRLLRRRRR).symm.trans geometryR02LRRLLRRRRR) hit

theorem areaR02LRRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLLRRRR 2 hit with left | right
  · exact areaR02LRRLLRRRRL p w left
  · exact areaR02LRRLLRRRRR p w right

theorem areaR02LRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLLRRR 1 hit with left | right
  · exact areaR02LRRLLRRRL p w left
  · exact areaR02LRRLLRRRR p w right

theorem areaR02LRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLLRR 0 hit with left | right
  · exact areaR02LRRLLRRL p w left
  · exact areaR02LRRLLRRR p w right

theorem areaR02LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLLR 6 hit with left | right
  · exact areaR02LRRLLRL p w left
  · exact areaR02LRRLLRR p w right

theorem areaR02LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLL 4 hit with left | right
  · exact areaR02LRRLLL p w left
  · exact areaR02LRRLLR p w right

def boxR02LRRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02LRRLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))

theorem geometryR02LRRLRL : EfficientHigh.check ruleR02LRRLRL boxR02LRRLRL = true := by decide +kernel

theorem areaR02LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLRL boxR02LRRLRL).symm.trans geometryR02LRRLRL) hit

def boxR02LRRLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02LRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRRLRR : EfficientHigh.check ruleR02LRRLRR boxR02LRRLRR = true := by decide +kernel

theorem areaR02LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLRR boxR02LRRLRR).symm.trans geometryR02LRRLRR) hit

theorem areaR02LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRLR 4 hit with left | right
  · exact areaR02LRRLRL p w left
  · exact areaR02LRRLRR p w right

theorem areaR02LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRL 8 hit with left | right
  · exact areaR02LRRLL p w left
  · exact areaR02LRRLR p w right

def boxR02LRRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LRRR : EfficientHigh.check ruleR02LRRR boxR02LRRR = true := by decide +kernel

theorem areaR02LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRR boxR02LRRR).symm.trans geometryR02LRRR) hit

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRR 5 hit with left | right
  · exact areaR02LRRL p w left
  · exact areaR02LRRR p w right

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RRRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RRRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RRRLLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLL : EfficientHigh.check ruleR02RRRLLL boxR02RRRLLL = true := by decide +kernel

theorem areaR02RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLL boxR02RRRLLL).symm.trans geometryR02RRRLLL) hit

def boxR02RRRLLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLR : EfficientHigh.check ruleR02RRRLLR boxR02RRRLLR = true := by decide +kernel

theorem areaR02RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLR boxR02RRRLLR).symm.trans geometryR02RRRLLR) hit

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLL 4 hit with left | right
  · exact areaR02RRRLLL p w left
  · exact areaR02RRRLLR p w right

def boxR02RRRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR02RRRLR : EfficientHigh.check ruleR02RRRLR boxR02RRRLR = true := by decide +kernel

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLR boxR02RRRLR).symm.trans geometryR02RRRLR) hit

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 8 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := by decide +kernel

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 5 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (609,54,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03LL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLLL : EfficientHigh.check ruleR03RRLLL boxR03RRLLL = true := by decide +kernel

theorem areaR03RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLL boxR03RRLLL).symm.trans geometryR03RRLLL) hit

def boxR03RRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLLR : EfficientHigh.check ruleR03RRLLR boxR03RRLLR = true := by decide +kernel

theorem areaR03RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLLR boxR03RRLLR).symm.trans geometryR03RRLLR) hit

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLL 8 hit with left | right
  · exact areaR03RRLLL p w left
  · exact areaR03RRLLR p w right

def boxR03RRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RRLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RRLRL : EfficientHigh.check ruleR03RRLRL boxR03RRLRL = true := by decide +kernel

theorem areaR03RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRL boxR03RRLRL).symm.trans geometryR03RRLRL) hit

def boxR03RRLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03RRLRR : EfficientHigh.check ruleR03RRLRR boxR03RRLRR = true := by decide +kernel

theorem areaR03RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRR boxR03RRLRR).symm.trans geometryR03RRLRR) hit

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLR 8 hit with left | right
  · exact areaR03RRLRL p w left
  · exact areaR03RRLRR p w right

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 5 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (609,67,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLL : EfficientHigh.check ruleR04RRLLL boxR04RRLLL = true := by decide +kernel

theorem areaR04RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLL boxR04RRLLL).symm.trans geometryR04RRLLL) hit

def boxR04RRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLR : EfficientHigh.check ruleR04RRLLR boxR04RRLLR = true := by decide +kernel

theorem areaR04RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLR boxR04RRLLR).symm.trans geometryR04RRLLR) hit

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLL 8 hit with left | right
  · exact areaR04RRLLL p w left
  · exact areaR04RRLLR p w right

def boxR04RRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RRLRL : EfficientHigh.check ruleR04RRLRL boxR04RRLRL = true := by decide +kernel

theorem areaR04RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRL boxR04RRLRL).symm.trans geometryR04RRLRL) hit

def boxR04RRLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04RRLRR : EfficientHigh.check ruleR04RRLRR boxR04RRLRR = true := by decide +kernel

theorem areaR04RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRR boxR04RRLRR).symm.trans geometryR04RRLRR) hit

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLR 8 hit with left | right
  · exact areaR04RRLRL p w left
  · exact areaR04RRLRR p w right

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 5 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RRRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRL : EfficientHigh.check ruleR04RRRRL boxR04RRRRL = true := by decide +kernel

theorem areaR04RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRL boxR04RRRRL).symm.trans geometryR04RRRRL) hit

def boxR04RRRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 3, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RRRRR : EfficientHigh.check ruleR04RRRRR boxR04RRRRR = true := by decide +kernel

theorem areaR04RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRR boxR04RRRRR).symm.trans geometryR04RRRRR) hit

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRR 8 hit with left | right
  · exact areaR04RRRRL p w left
  · exact areaR04RRRRR p w right

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 5 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (609,67,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-7495305551611638,-4305441243766195),(5439393586742556,10878787173485113),(-11284772628661727,-10763603109415486),(-5439393586742557,0),(-7644990791706626,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (609,67,8,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(649432036633752,5439393586742556),(-7223422161243371,-4305441243766195),(0,4783905829905857),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (609,78,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(0,5439393586742556),(-7784713348849930,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (609,78,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-13579484901324382,-12916323731298583),(10878787173485113,21607886945147418),(-17221764975064777,-11029788905823173),(-5439393586742557,0),(-7500312113245394,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-13579484901324382,-12916323731298583),(10878787173485113,16243337059316265),(-17221764975064777,-11029788905823173),(-5439393586742557,0),(-7500312113245394,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨47237228989956096,[2, 7, 3, 1, 0]⟩,.terminal⟩,⟨⟨24820365047971840,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-13579484901324382,-12916323731298583),(16243337059316265,21607886945147418),(-17221764975064777,-11029788905823173),(-5439393586742557,0),(-7500312113245394,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨4461249582668544,[5, 0, 2, 8, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12793992817436928,[2, 1, 5, 0]⟩,.terminal⟩,⟨⟨54802351637822464,[2, 7, 3, 1, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (609,196,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,336026293221350912),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(56593902016227524,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRL : Box := [(56593902016227524,75458536021636699),(336026293221350912,337794852659358022),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRRLL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRRLL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLL : EfficientHigh.check ruleR09RRRLL boxR09RRRLL = true := by decide +kernel

theorem areaR09RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLL boxR09RRRLL).symm.trans geometryR09RRRLL) hit

def boxR09RRRLR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RRRLR : EfficientHigh.check ruleR09RRRLR boxR09RRRLR = true := by decide +kernel

theorem areaR09RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLR boxR09RRRLR).symm.trans geometryR09RRRLR) hit

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRL 4 hit with left | right
  · exact areaR09RRRLL p w left
  · exact areaR09RRRLR p w right

def boxR09RRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRRRL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRL : EfficientHigh.check ruleR09RRRRL boxR09RRRRL = true := by decide +kernel

theorem areaR09RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRL boxR09RRRRL).symm.trans geometryR09RRRRL) hit

def boxR09RRRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRRRRL : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRRRRLL : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRLL : EfficientHigh.check ruleR09RRRRRLL boxR09RRRRRLL = true := by decide +kernel

theorem areaR09RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRLL boxR09RRRRRLL).symm.trans geometryR09RRRRRLL) hit

def boxR09RRRRRLR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRRRRLR : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRLR : EfficientHigh.check ruleR09RRRRRLR boxR09RRRRRLR = true := by decide +kernel

theorem areaR09RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRLR boxR09RRRRRLR).symm.trans geometryR09RRRRRLR) hit

theorem areaR09RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRRL 0 hit with left | right
  · exact areaR09RRRRRLL p w left
  · exact areaR09RRRRRLR p w right

def boxR09RRRRRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRRRRR : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRRR : EfficientHigh.check ruleR09RRRRRR boxR09RRRRRR = true := by decide +kernel

theorem areaR09RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRRR boxR09RRRRRR).symm.trans geometryR09RRRRRR) hit

theorem areaR09RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRR 0 hit with left | right
  · exact areaR09RRRRRL p w left
  · exact areaR09RRRRRR p w right

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRR 4 hit with left | right
  · exact areaR09RRRRL p w left
  · exact areaR09RRRRR p w right

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 5 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (609,530,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,336026293221350912),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(56593902016227524,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10RRL : Box := [(56593902016227524,75458536021636699),(336026293221350912,337794852659358022),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10RRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10RRRLL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10RRRLRL : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RRRLRL : EfficientHigh.check ruleR10RRRLRL boxR10RRRLRL = true := by decide +kernel

theorem areaR10RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRL boxR10RRRLRL).symm.trans geometryR10RRRLRL) hit

def boxR10RRRLRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10RRRLRR : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLRR : EfficientHigh.check ruleR10RRRLRR boxR10RRRLRR = true := by decide +kernel

theorem areaR10RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRR boxR10RRRLRR).symm.trans geometryR10RRRLRR) hit

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLR 0 hit with left | right
  · exact areaR10RRRLRL p w left
  · exact areaR10RRRLRR p w right

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 4 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 5 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (609,530,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,336026293221350912),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(56593902016227524,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRL : Box := [(56593902016227524,75458536021636699),(336026293221350912,337794852659358022),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRRLL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRRLL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRLL : EfficientHigh.check ruleR11RRRLL boxR11RRRLL = true := by decide +kernel

theorem areaR11RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLL boxR11RRRLL).symm.trans geometryR11RRRLL) hit

def boxR11RRRLR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRRLRL : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRRLRL : EfficientHigh.check ruleR11RRRLRL boxR11RRRLRL = true := by decide +kernel

theorem areaR11RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLRL boxR11RRRLRL).symm.trans geometryR11RRRLRL) hit

def boxR11RRRLRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRRLRR : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRLRR : EfficientHigh.check ruleR11RRRLRR boxR11RRRLRR = true := by decide +kernel

theorem areaR11RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLRR boxR11RRRLRR).symm.trans geometryR11RRRLRR) hit

theorem areaR11RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRLR 0 hit with left | right
  · exact areaR11RRRLRL p w left
  · exact areaR11RRRLRR p w right

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRL 4 hit with left | right
  · exact areaR11RRRLL p w left
  · exact areaR11RRRLR p w right

def boxR11RRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRRRL : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRL : EfficientHigh.check ruleR11RRRRL boxR11RRRRL = true := by decide +kernel

theorem areaR11RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRL boxR11RRRRL).symm.trans geometryR11RRRRL) hit

def boxR11RRRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRRRRL : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RRRRRL : EfficientHigh.check ruleR11RRRRRL boxR11RRRRRL = true := by decide +kernel

theorem areaR11RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRRL boxR11RRRRRL).symm.trans geometryR11RRRRRL) hit

def boxR11RRRRRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRRRRR : FullHigh.Rule := .corner [⟨⟨61105488915275520,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10952105122652416,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRRR : EfficientHigh.check ruleR11RRRRRR boxR11RRRRRR = true := by decide +kernel

theorem areaR11RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRRR boxR11RRRRRR).symm.trans geometryR11RRRRRR) hit

theorem areaR11RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRRR 0 hit with left | right
  · exact areaR11RRRRRL p w left
  · exact areaR11RRRRRR p w right

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRR 4 hit with left | right
  · exact areaR11RRRRL p w left
  · exact areaR11RRRRR p w right

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 5 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (609,530,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,336026293221350912),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(56593902016227524,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RRL : Box := [(56593902016227524,75458536021636699),(336026293221350912,337794852659358022),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RRRLL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRRLL : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RRRLL : EfficientHigh.check ruleR12RRRLL boxR12RRRLL = true := by decide +kernel

theorem areaR12RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLL boxR12RRRLL).symm.trans geometryR12RRRLL) hit

def boxR12RRRLR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RRRLRL : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRL : EfficientHigh.check ruleR12RRRLRL boxR12RRRLRL = true := by decide +kernel

theorem areaR12RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRL boxR12RRRLRL).symm.trans geometryR12RRRLRL) hit

def boxR12RRRLRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRRLRR : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RRRLRR : EfficientHigh.check ruleR12RRRLRR boxR12RRRLRR = true := by decide +kernel

theorem areaR12RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRR boxR12RRRLRR).symm.trans geometryR12RRRLRR) hit

theorem areaR12RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLR 0 hit with left | right
  · exact areaR12RRRLRL p w left
  · exact areaR12RRRLRR p w right

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRL 4 hit with left | right
  · exact areaR12RRRLL p w left
  · exact areaR12RRRLR p w right

def boxR12RRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RRRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRRRL : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RRRRL : EfficientHigh.check ruleR12RRRRL boxR12RRRRL = true := by decide +kernel

theorem areaR12RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRL boxR12RRRRL).symm.trans geometryR12RRRRL) hit

def boxR12RRRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RRRRRL : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR12RRRRRLL : Box := [(56593902016227524,61310060517579817),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRRRLL : EfficientHigh.check ruleR12RRRRRLL boxR12RRRRRLL = true := by decide +kernel

theorem areaR12RRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLL boxR12RRRRRLL).symm.trans geometryR12RRRRRLL) hit

def boxR12RRRRRLR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRRRRLR : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RRRRRLR : EfficientHigh.check ruleR12RRRRRLR boxR12RRRRRLR = true := by decide +kernel

theorem areaR12RRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRLR boxR12RRRRRLR).symm.trans geometryR12RRRRRLR) hit

theorem areaR12RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRRL 0 hit with left | right
  · exact areaR12RRRRRLL p w left
  · exact areaR12RRRRRLR p w right

def boxR12RRRRRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR12RRRRRR : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RRRRRR : EfficientHigh.check ruleR12RRRRRR boxR12RRRRRR = true := by decide +kernel

theorem areaR12RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRRR boxR12RRRRRR).symm.trans geometryR12RRRRRR) hit

theorem areaR12RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRRR 0 hit with left | right
  · exact areaR12RRRRRL p w left
  · exact areaR12RRRRRR p w right

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRR 4 hit with left | right
  · exact areaR12RRRRL p w left
  · exact areaR12RRRRR p w right

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 5 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (609,533,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,336026293221350912),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(56593902016227524,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13RRL : Box := [(56593902016227524,75458536021636699),(336026293221350912,337794852659358022),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13RRRL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13RRRLL : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-9149062643003164),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13RRRLL : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13RRRLL : EfficientHigh.check ruleR13RRRLL boxR13RRRLL = true := by decide +kernel

theorem areaR13RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLL boxR13RRRLL).symm.trans geometryR13RRRLL) hit

def boxR13RRRLR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13RRRLRL : Box := [(56593902016227524,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13RRRLRL : FullHigh.Rule := .corner [⟨⟨60151618646223872,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8385058303220480,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨1117850343969280,[2, 7, 3, 5, 0]⟩,.terminal⟩,⟨⟨2403066744514304,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRLRL : EfficientHigh.check ruleR13RRRLRL boxR13RRRLRL = true := by decide +kernel

theorem areaR13RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRL boxR13RRRLRL).symm.trans geometryR13RRRLRL) hit

def boxR13RRRLRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9149062643003164,-8610882487532389),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13RRRLRR : FullHigh.Rule := .corner [⟨⟨60952482220000256,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10322699562737664,[5, 0, 6, 2, 7, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨739332532546816,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨43079722643200,[2, 7, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13RRRLRR : EfficientHigh.check ruleR13RRRLRR boxR13RRRLRR = true := by decide +kernel

theorem areaR13RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLRR boxR13RRRLRR).symm.trans geometryR13RRRLRR) hit

theorem areaR13RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLR 0 hit with left | right
  · exact areaR13RRRLRL p w left
  · exact areaR13RRRLRR p w right

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRL 4 hit with left | right
  · exact areaR13RRRLL p w left
  · exact areaR13RRRLR p w right

def boxR13RRRR : Box := [(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR13RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR13RRRR : EfficientHigh.check ruleR13RRRR boxR13RRRR = true := by decide +kernel

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRR boxR13RRRR).symm.trans geometryR13RRRR) hit

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 5 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (609,533,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(10878787173485113,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(10878787173485113,21757574346970226),(-10763603109415486,-9687242798473938),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨14902999324494848,[2, 1, 5, 0]⟩,.terminal⟩,⟨⟨41904963570649344,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7078630354085632,[0, 2, 7, 3, 8, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8171000788698112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(10878787173485113,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14RL : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(10878787173485113,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14RLL : Box := [(66026219018932111,75458536021636699),(336026293221350912,337794852659358022),(0,14148475504056880),(10878787173485113,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨14902999324494848,[2, 1, 5, 0]⟩,.terminal⟩,⟨⟨41904963570649344,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7078630354085632,[0, 2, 7, 3, 8, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8171000788698112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(10878787173485113,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14RLRL : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR14RLRL : EfficientHigh.check ruleR14RLRL boxR14RLRL = true := by decide +kernel

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRL boxR14RLRL).symm.trans geometryR14RLRL) hit

def boxR14RLRR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14RLRR : FullHigh.Rule := .corner [⟨⟨14902999324494848,[2, 1, 5, 0]⟩,.terminal⟩,⟨⟨41904963570649344,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7078630354085632,[0, 2, 7, 3, 8, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8171000788698112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RLRR : EfficientHigh.check ruleR14RLRR boxR14RLRR = true := by decide +kernel

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRR boxR14RLRR).symm.trans geometryR14RLRR) hit

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 3 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(10878787173485113,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨14902999324494848,[2, 1, 5, 0]⟩,.terminal⟩,⟨⟨41904963570649344,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7078630354085632,[0, 2, 7, 3, 8, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8171000788698112,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (609,540,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (609,919,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0609B000
